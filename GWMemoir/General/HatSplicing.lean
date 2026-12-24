import GWMemoir.General.NeckProjection
import GWMemoir.GwIsoFibSwap
import GWMemoir.P1BunN2Taut

/-!
# The hat splicing of the `(0,1)`-forms at all the nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, pp. 50–52 (the hat
gluing `⊕̂_a`, the hat anti-gluing, formula (2.12), Theorem 2.50), §2.5, p. 54, and §3.6, p. 92: the
projections `ρ_a`, obtained by implanting the hat gluing and the hat anti-gluing at the nodes.

`X` is an arbitrary nodal surface.  A `(0,1)`-form `ξ` is described by finitely many blocks: those
over the discs, off the nodes, indexed by a finite set `D`, and at every nodal point `x` the
coordinates, indexed by a finite set `K`, of the value of `ξ` on `∂_s` in positive polar
coordinates, all of class `H^{2+m,δ_m}` on level `m`.  The memoir uses negative polar coordinates
`(s', t') = (-s, -t)` at one of the points of a pair; there `∂_{s'} = -∂_s`, so the pair `(ξ⁺, ξ⁻)`
is `(w_x, -w_y(-s', -t'))`.

## Main results

* `FormBlocks D K X`: the sc-Banach space of the blocks.
* `formInsertion`: the insertion of the splicing of Theorem 2.50 at all the nodes;
  **`hatProj`**: the projection `ρ_a`, `a = (a_n)`; `hatProj_apply`, `hatProjAt_comm`,
  `hatProj_eq_prod` (the product of the commuting projections of the nodes), `hatProj_zero`,
  `hatProj_proj`, `hatProj_fst` (the disc blocks are not changed), **`hatProj_eq_self_iff`** (the
  hat anti-gluing vanishes at the nodes with `a_n ≠ 0`).
* **`memoir_theorem_2_50_nodes`**: `(a, ξ) ↦ ρ_a ξ` is sc-smooth on `(B_{1/2})^{#D} ⊕ F`.
* `hatFormula`: formula (2.12) in positive polar coordinates at both points; it is symmetric in the
  two points.  **`hatProj_neck`**: the neck blocks of `ρ_a ξ` are given by it; `hatProj_neck_zero`:
  they are those of `ξ` at a node with `a_n = 0`.
* **`hatProj_order`**: `ρ_a` does not depend on the order in the nodal pairs, on the tuples whose
  neck blocks are `χ F`, `χ` the cut-off in the blocks and `F` a `1`-periodic function; no other
  tuples come from forms.
* `HatInvariant`, `hatSubspaceSplicing`: the splicing on an invariant sc-subspace.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open Neck (IsCutoff βa F3 F4 glLength glTwist reflH shH mulHL Van)

/-! ## 1. The lifts of `ℝ^± × S¹` into the neck blocks -/

section Lifts

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (n : ℕ)

/-- `[ξ⁺] ↦ χ ξ⁺`, from `H^{2+n,δ_n}(ℝ⁺ × S¹)` to the neck blocks. -/
def hatLiftX : (Neck.scHalfPosOff 2 δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (Neck.LPo 2 δ h0 hmono n).liftQL (mulHL _ (mult_reinsCut 0 (2 + n))) fun u hu =>
    Neck.eq_zero_of_van_univ (Neck.van_mulHL (Neck.memLo.1 hu) _ fun s _ hs => reinsCut_zero (by
      simp only [mem_Ioi, not_lt] at hs; linarith))

/-- `[ξ⁻] ↦ -χ ξ⁻(-s, -t)`, from `H^{2+n,δ_n}(ℝ⁻ × S¹)` to the neck blocks. -/
def hatLiftY : (Neck.scHalfNegOff 2 δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (Neck.LNo 2 δ h0 hmono n).liftQL (-((mulHL _ (mult_reinsCut 0 (2 + n))).comp (reflH 0 0)))
    fun u hu => neg_eq_zero.2 (Neck.eq_zero_of_van_univ (Neck.van_mulHL (I := Ioi 0)
      (Neck.van_reflH (Neck.memLo.1 hu) 0 0 fun s hs => by
        simp only [mem_Ioi] at hs; simp only [mem_Iio]; linarith) _
      fun s _ hs => reinsCut_zero (by simp only [mem_Ioi, not_lt] at hs; linarith)))

lemma hatLiftX_mk (u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    hatLiftX δ h0 hmono n (Neck.qPo 2 δ h0 hmono n u) = mulHL _ (mult_reinsCut 0 (2 + n)) u := rfl

lemma hatLiftY_mk (u : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) :
    hatLiftY δ h0 hmono n (Neck.qNo 2 δ h0 hmono n u) =
      -mulHL _ (mult_reinsCut 0 (2 + n)) (reflH 0 0 u) := rfl

lemma hatLiftX_incl (m : ℕ) (p : (Neck.scHalfPosOff 2 δ h0 hmono) (m + 1)) :
    (Neck.scCylOff 2 δ h0 hmono).incl m (hatLiftX δ h0 hmono (m + 1) p) =
      hatLiftX δ h0 hmono m ((Neck.scHalfPosOff 2 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qPo 2 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

lemma hatLiftY_incl (m : ℕ) (p : (Neck.scHalfNegOff 2 δ h0 hmono) (m + 1)) :
    (Neck.scCylOff 2 δ h0 hmono).incl m (hatLiftY δ h0 hmono (m + 1) p) =
      hatLiftY δ h0 hmono m ((Neck.scHalfNegOff 2 δ h0 hmono).incl m p) := by
  obtain ⟨a, rfl⟩ : ∃ a, Neck.qNo 2 δ h0 hmono (m + 1) a = p := Submodule.mkQ_surjective _ p
  exact valCLM_injective rfl

/-- The lift of the component `ξ⁺` of a pair. -/
def hatLamX : (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] (Neck.scCylOff 2 δ h0 hmono) n :=
  (hatLiftX δ h0 hmono n).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The lift of the component `ξ⁻` of a pair. -/
def hatLamY : (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] (Neck.scCylOff 2 δ h0 hmono) n :=
  (hatLiftY δ h0 hmono n).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The element `(f, -g(-s', -t'))` of `F`, for the blocks `f`, `g` at the two points. -/
def hatPairOf (f g : H (2 + n) (Neck.δ_nonneg δ h0 hmono n)) : (Neck.scFHat 2 δ h0 hmono) n :=
  (Neck.qPo 2 δ h0 hmono n f, Neck.qNo 2 δ h0 hmono n (-reflH 0 0 g))

end Lifts

/-! ## 2. The blocks, the pairs and the reinsertion -/

section Blocks

variable (D K : Type) [Fintype D] [Fintype K] {m : ℕ} (X : NodalSurface m)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The space of the blocks of the forms**: `D` indexes the blocks over the discs, `K` the
coordinates at the nodal points; level `m` is `H^{2+m,δ_m}`. -/
def FormBlocks : ScBanach :=
  (finPiSc fun _ : D => Neck.scCylOff 2 δ h0 hmono).prod
    (finPiSc fun _ : nodalPts X × K => Neck.scCylOff 2 δ h0 hmono)

variable {D K X}

/-- The neck block at the nodal point `x`, coordinate `k`, as an operator on level `n`. -/
def formNeckL (n : ℕ) (x : nodalPts X) (k : K) :
    (FormBlocks D K X δ h0 hmono) n →L[ℝ] H (2 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  (ContinuousLinearMap.proj (x, k)).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The neck block at the nodal point `x`, coordinate `k`. -/
def formNeck {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    (v : (FormBlocks D K X δ h0 hmono) 0) (x : nodalPts X) (k : K) :
    H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) := v.2 (x, k)

/-- The pair `(w_x, -w_y(-s', -t'))` on level `n`. -/
def formPairL (n : ℕ) (x y : nodalPts X) (k : K) :
    (FormBlocks D K X δ h0 hmono) n →L[ℝ] (Neck.scFHat 2 δ h0 hmono) n :=
  ((Neck.qPo 2 δ h0 hmono n).comp (formNeckL δ h0 hmono n x k)).prod
    ((Neck.qNo 2 δ h0 hmono n).comp (-((reflH 0 0).comp (formNeckL δ h0 hmono n y k))))

open Classical in
/-- The neck block `j` of the reinsertion at `(x, y)`, coordinate `k`. -/
def formInsBlk (n : ℕ) (x y : nodalPts X) (k : K) (j : nodalPts X × K) :
    (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] (Neck.scCylOff 2 δ h0 hmono) n :=
  if j = (x, k) then hatLamX δ h0 hmono n
  else if j = (y, k) then hatLamY δ h0 hmono n
  else 0

/-- **The reinsertion** `(ξ⁺, ξ⁻) ↦ (χ ξ⁺, -χ ξ⁻(-s, -t))` into the neck blocks at `x`, `y`,
coordinate `k`; the other blocks are `0`. -/
def formInsL (n : ℕ) (x y : nodalPts X) (k : K) :
    (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] (FormBlocks D K X δ h0 hmono) n :=
  (0 : (Neck.scFHat 2 δ h0 hmono) n →L[ℝ] _).prod
    (ContinuousLinearMap.pi fun j => formInsBlk δ h0 hmono n x y k j)

lemma formInsL_x (n : ℕ) (x y : nodalPts X) (k : K) (p : (Neck.scFHat 2 δ h0 hmono) n) :
    (formInsL (D := D) δ h0 hmono n x y k p).2 (x, k) = hatLiftX δ h0 hmono n p.1 := by
  change formInsBlk δ h0 hmono n x y k (x, k) p = _
  rw [formInsBlk, if_pos rfl]; rfl

lemma formInsL_y (n : ℕ) {x y : nodalPts X} (hxy : x ≠ y) (k : K)
    (p : (Neck.scFHat 2 δ h0 hmono) n) :
    (formInsL (D := D) δ h0 hmono n x y k p).2 (y, k) = hatLiftY δ h0 hmono n p.2 := by
  change formInsBlk δ h0 hmono n x y k (y, k) p = _
  rw [formInsBlk, if_neg (fun h => hxy (congrArg Prod.fst h).symm), if_pos rfl]; rfl

lemma formInsL_other (n : ℕ) {x y : nodalPts X} {k : K} {j : nodalPts X × K} (hx : j ≠ (x, k))
    (hy : j ≠ (y, k)) (p : (Neck.scFHat 2 δ h0 hmono) n) :
    (formInsL (D := D) δ h0 hmono n x y k p).2 j = 0 := by
  change formInsBlk δ h0 hmono n x y k j p = _
  rw [formInsBlk, if_neg hx, if_neg hy]; rfl

omit [Fintype D] [Fintype K] in
lemma formInsBlk_incl (x y : nodalPts X) (k : K) (j : nodalPts X × K) (n : ℕ)
    (p : (Neck.scFHat 2 δ h0 hmono) (n + 1)) :
    (Neck.scCylOff 2 δ h0 hmono).incl n (formInsBlk δ h0 hmono (n + 1) x y k j p) =
      formInsBlk δ h0 hmono n x y k j ((Neck.scFHat 2 δ h0 hmono).incl n p) := by
  unfold formInsBlk
  split_ifs
  · exact hatLiftX_incl δ h0 hmono n p.1
  · exact hatLiftY_incl δ h0 hmono n p.2
  · exact map_zero _

/-- **The pair of the neck blocks at `(x, y)`**, coordinate `k`, as an sc-operator. -/
def formPair (x y : nodalPts X) (k : K) :
    ScOperator (FormBlocks D K X δ h0 hmono) (Neck.scFHat 2 δ h0 hmono) where
  lvl n := formPairL δ h0 hmono n x y k
  incl_comm n v := by
    refine Prod.ext ?_ ?_
    · change Neck.qPo 2 δ h0 hmono n ((Neck.scCylOff 2 δ h0 hmono).incl n
          (formNeckL δ h0 hmono (n + 1) x k v)) = Neck.qPo 2 δ h0 hmono n
            (formNeckL δ h0 hmono n x k ((FormBlocks D K X δ h0 hmono).incl n v))
      exact congrArg _ (valCLM_injective rfl)
    · change Neck.qNo 2 δ h0 hmono n ((Neck.scCylOff 2 δ h0 hmono).incl n
          (-reflH 0 0 (formNeckL δ h0 hmono (n + 1) y k v))) =
        Neck.qNo 2 δ h0 hmono n (-reflH 0 0 (formNeckL δ h0 hmono n y k
          ((FormBlocks D K X δ h0 hmono).incl n v)))
      exact congrArg _ (valCLM_injective rfl)

/-- **The reinsertion** as an sc-operator. -/
def formIns (x y : nodalPts X) (k : K) :
    ScOperator (Neck.scFHat 2 δ h0 hmono) (FormBlocks D K X δ h0 hmono) where
  lvl n := formInsL δ h0 hmono n x y k
  incl_comm n p := by
    refine Prod.ext ?_ (funext fun j => formInsBlk_incl δ h0 hmono x y k j n p)
    change ((FormBlocks D K X δ h0 hmono).incl n (formInsL δ h0 hmono (n + 1) x y k p)).1 = 0
    exact map_zero ((finPiSc fun _ : D => Neck.scCylOff 2 δ h0 hmono).incl n)

lemma formPair_apply (x y : nodalPts X) (k : K) (v : (FormBlocks D K X δ h0 hmono) 0) :
    formPair δ h0 hmono x y k 0 v =
      hatPairOf δ h0 hmono 0 (formNeck v x k) (formNeck v y k) := rfl

/-- The pair of a reinsertion vanishes where the reinsertion has no block. -/
lemma formPair_formIns_zero {x y x' y' : nodalPts X} {k k' : K}
    (h : k' ≠ k ∨ (x' ≠ x ∧ x' ≠ y ∧ y' ≠ x ∧ y' ≠ y)) (p : (Neck.scFHat 2 δ h0 hmono) 0) :
    formPair (D := D) δ h0 hmono x' y' k' 0 (formIns δ h0 hmono x y k 0 p) = 0 := by
  have hj : ∀ {z z' : nodalPts X}, (k' ≠ k ∨ z ≠ z') → (z, k') ≠ (z', k) := fun h e => by
    rcases h with h | h
    · exact h (congrArg Prod.snd e)
    · exact h (congrArg Prod.fst e)
  have ex := formInsL_other (D := D) δ h0 hmono 0 (hj (h.imp_right fun h => h.1))
    (hj (h.imp_right fun h => h.2.1)) p
  have ey := formInsL_other (D := D) δ h0 hmono 0 (hj (h.imp_right fun h => h.2.2.1))
    (hj (h.imp_right fun h => h.2.2.2)) p
  refine Prod.ext ?_ ?_
  · change Neck.qPo 2 δ h0 hmono 0 ((formInsL (D := D) δ h0 hmono 0 x y k p).2 (x', k')) = 0
    rw [ex]; exact map_zero _
  · change Neck.qNo 2 δ h0 hmono 0
      (-reflH 0 0 ((formInsL (D := D) δ h0 hmono 0 x y k p).2 (y', k'))) = 0
    rw [ey]
    change Neck.qNo 2 δ h0 hmono 0 (-reflH 0 0 0) = 0
    rw [map_zero, neg_zero, map_zero]

/-- The pair of the reinsertion at the same nodal points. -/
lemma formPair_formIns_self {x y : nodalPts X} (hxy : x ≠ y) (k : K)
    (p : (Neck.scFHat 2 δ h0 hmono) 0) :
    formPair (D := D) δ h0 hmono x y k 0 (formIns δ h0 hmono x y k 0 p) =
      hatPairOf δ h0 hmono 0 (hatLiftX δ h0 hmono 0 p.1) (hatLiftY δ h0 hmono 0 p.2) := by
  rw [formPair_apply]
  have e1 : formNeck (formIns (D := D) δ h0 hmono x y k 0 p) x k = hatLiftX δ h0 hmono 0 p.1 :=
    formInsL_x δ h0 hmono 0 x y k p
  have e2 : formNeck (formIns (D := D) δ h0 hmono x y k 0 p) y k = hatLiftY δ h0 hmono 0 p.2 :=
    formInsL_y δ h0 hmono 0 hxy k p
  rw [e1, e2]

section Anti

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)

open Neck in
/-- **The hat anti-gluing does not see the reinsertion**, for `R ≥ 4`: the reinsertion changes `ξ⁺`
only for `s ≤ 1` and `ξ⁻` only for `s' ≥ -1`. -/
theorem antiHat_formPair_formIns (hR : 4 ≤ R) {x y : nodalPts X} (hxy : x ≠ y) (k : K)
    (p : (Neck.scFHat 2 δ h0 hmono) 0) :
    (PhiHat 2 δ h0 hmono hβ hR2 ϑ 0
      (formPair (D := D) δ h0 hmono x y k 0 (formIns δ h0 hmono x y k 0 p))).2 =
      (PhiHat 2 δ h0 hmono hβ hR2 ϑ 0 p).2 := by
  obtain ⟨p, r⟩ := p
  obtain ⟨v, rfl⟩ : ∃ v : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0), qPo 2 δ h0 hmono 0 v = p :=
    Submodule.mkQ_surjective _ p
  obtain ⟨w, rfl⟩ : ∃ w : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0), qNo 2 δ h0 hmono 0 w = r :=
    Submodule.mkQ_surjective _ r
  refine (congrArg (fun z => (PhiHat 2 δ h0 hmono hβ hR2 ϑ 0 z).2)
    (formPair_formIns_self (D := D) δ h0 hmono hxy k
      (qPo 2 δ h0 hmono 0 v, qNo 2 δ h0 hmono 0 w))).trans ?_
  change mulHL _ (m5 hβ R (2 + 0)) (mulHL _ (mult_reinsCut 0 (2 + 0)) v) +
      mulHL _ (m1 hβ R (2 + 0)) (shH R ϑ (-reflH 0 0
        (-mulHL _ (mult_reinsCut 0 (2 + 0)) (reflH 0 0 w)))) =
    mulHL _ (m5 hβ R (2 + 0)) v + mulHL _ (m1 hβ R (2 + 0)) (shH R ϑ w)
  congr 1
  · refine sub_eq_zero.1 ?_
    rw [← map_sub]
    refine eq_zero_of_van_univ (van_mulHL (I := Ioi ((0 : ℝ) + 1))
      (van_mulHL_sub_self _ (fun s hs => reinsCut_one (le_of_lt hs)) v) _ fun s _ hs => ?_)
    simp only [mem_Ioi, not_lt] at hs
    rw [βa_one hβ (by linarith), sub_self]
  · refine sub_eq_zero.1 ?_
    rw [← map_sub, ← map_sub]
    have e : -reflH 0 0 (-mulHL _ (mult_reinsCut 0 (2 + 0)) (reflH 0 0 w)) - w =
        reflH 0 0 (mulHL _ (mult_reinsCut 0 (2 + 0)) (reflH 0 0 w) - reflH 0 0 w) := by
      rw [map_neg, neg_neg, map_sub, reflH_reflH]
    rw [e]
    have h1 : Van (Iio (-1 : ℝ)) (valCLM (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) (reflH 0 0
        (mulHL _ (mult_reinsCut 0 (2 + 0)) (reflH 0 0 w) - reflH 0 0 w))) :=
      van_reflH (van_mulHL_sub_self (J := Ioi ((0 : ℝ) + 1)) _
        (fun s hs => reinsCut_one (le_of_lt hs)) _) 0 0 fun s hs => by
          simp only [mem_Iio] at hs; simp only [mem_Ioi]; linarith
    refine eq_zero_of_van_univ (van_mulHL (I := Iio (R - 1))
      (van_shH h1 R ϑ fun s hs => by simp only [mem_Iio] at hs ⊢; linarith) _ fun s _ hs => ?_)
    simp only [mem_Iio, not_lt] at hs
    exact βa_zero hβ (by linarith)

end Anti

/-! ## 3. The splicing on the blocks -/

variable (o : NodeOrder X) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `π̂_a` fixes `x ∈ F` exactly when the hat anti-gluing of `x` vanishes, for `0 < |a| < 1/2`. -/
lemma hatProj_two_eq_self_iff {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (x : (Neck.scFHat 2 δ h0 hmono) 0) :
    Neck.spl249_hatProj δ h0 hmono hβ a x = x ↔
      (Neck.PhiHat 2 δ h0 hmono hβ (Neck.two_le_glLength ha0 ha) (glTwist a) 0 x).2 = 0 := by
  have e : Neck.spl249_hatProj δ h0 hmono hβ a =
      Neck.piHatLvl 2 δ h0 hmono hβ (Neck.two_le_glLength ha0 ha) (glTwist a) 0 :=
    dif_pos (And.intro ha0 ha)
  rw [e]
  exact Neck.piHatLvl_eq_self_iff 2 δ h0 hmono hβ _ _ 0 x

variable (D K) in
/-- **The insertion of the splicing of Theorem 2.50 at all the nodes**, in all the coordinates. -/
def formInsertion :
    Insertion (Neck.spl249_hatSplicing δ h0 hmono hβ) (FormBlocks D K X δ h0 hmono) X.nodes where
  ι := X.nodes × K
  node i := i.1
  pair i := formPair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2
  ins i := formIns δ h0 hmono (o.fst i.1) (o.snd i.1) i.2
  ball := rfl
  proj_zero x := by
    change Neck.spl249_hatProj δ h0 hmono hβ 0 x = x
    simp [Neck.spl249_hatProj]
  pair_ins_ne := by
    rintro ⟨n, k⟩ ⟨n', k'⟩ h x
    refine formPair_formIns_zero δ h0 hmono ?_ x
    by_cases hk : k' = k
    · subst hk
      have hn : n' ≠ n := fun e => h (by rw [e])
      exact Or.inr ⟨o.fst_ne_fst hn, o.fst_ne_snd' hn, (o.fst_ne_snd' hn.symm).symm,
        o.snd_ne_snd hn⟩
    · exact Or.inl hk
  near i a ha x := by
    change Neck.spl249_hatProj δ h0 hmono hβ a _ = _
    by_cases h : a = 0
    · subst h; simp [Neck.spl249_hatProj]
    · rw [hatProj_two_eq_self_iff δ h0 hmono hβ h ha, map_sub]
      exact sub_eq_zero.2 (antiHat_formPair_formIns δ h0 hmono hβ _ _
        (Neck.four_lt_glLength h ha).le (o.fst_ne_snd i.1) i.2 x)

/-- **The projection `ρ_a` of all the nodes on the blocks of the forms**, `a = (a_n)`. -/
def hatProj (a : X.nodes → ℂ) :
    (FormBlocks D K X δ h0 hmono) 0 →L[ℝ] (FormBlocks D K X δ h0 hmono) 0 :=
  (formInsertion D K δ h0 hmono o hβ).proj a

/-- The projection implanted at the node `n`. -/
def hatProjAt (n : X.nodes) (a : ℂ) :
    (FormBlocks D K X δ h0 hmono) 0 →L[ℝ] (FormBlocks D K X δ h0 hmono) 0 :=
  (formInsertion D K δ h0 hmono o hβ).projAt n a

lemma hatProj_apply (a : X.nodes → ℂ) (v : (FormBlocks D K X δ h0 hmono) 0) :
    hatProj δ h0 hmono o hβ a v =
      v + ∑ i : X.nodes × K, formIns δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0
        (Neck.spl249_hatProj δ h0 hmono hβ (a i.1)
            (formPair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0 v) -
          formPair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0 v) :=
  (formInsertion D K δ h0 hmono o hβ).proj_apply a v

/-- **The projections of different nodes commute.** -/
theorem hatProjAt_comm {n n' : X.nodes} (h : n ≠ n') (a b : ℂ)
    (v : (FormBlocks D K X δ h0 hmono) 0) :
    hatProjAt δ h0 hmono o hβ n a (hatProjAt δ h0 hmono o hβ n' b v) =
      hatProjAt δ h0 hmono o hβ n' b (hatProjAt δ h0 hmono o hβ n a v) :=
  (formInsertion D K δ h0 hmono o hβ).projAt_comm h a b v

/-- **`ρ_a` is the product of the projections of the nodes, in any order.** -/
theorem hatProj_eq_prod (a : X.nodes → ℂ) (l : List X.nodes) (hl : l.Nodup)
    (hall : ∀ n, n ∈ l) (v : (FormBlocks D K X δ h0 hmono) 0) :
    hatProj δ h0 hmono o hβ a v =
      l.foldr (fun n w => hatProjAt δ h0 hmono o hβ n (a n) w) v :=
  (formInsertion D K δ h0 hmono o hβ).proj_eq_prod a l hl hall v

/-- **`ρ_0 = id`.** -/
theorem hatProj_zero (v : (FormBlocks D K X δ h0 hmono) 0) :
    hatProj δ h0 hmono o hβ 0 v = v := (formInsertion D K δ h0 hmono o hβ).proj_zero' v

/-- **`ρ_a ∘ ρ_a = ρ_a`.** -/
theorem hatProj_proj {a : X.nodes → ℂ} (ha : ∀ n, ‖a n‖ < 1 / 2)
    (v : (FormBlocks D K X δ h0 hmono) 0) :
    hatProj δ h0 hmono o hβ a (hatProj δ h0 hmono o hβ a v) = hatProj δ h0 hmono o hβ a v :=
  (formInsertion D K δ h0 hmono o hβ).proj_proj ha v

/-- **The disc blocks are not changed.** -/
theorem hatProj_fst (a : X.nodes → ℂ) (v : (FormBlocks D K X δ h0 hmono) 0) :
    (hatProj δ h0 hmono o hβ a v).1 = v.1 := by
  rw [hatProj_apply]
  have h := map_sum (ContinuousLinearMap.fst ℝ ((finPiSc fun _ : D => Neck.scCylOff 2 δ h0 hmono) 0)
      ((finPiSc fun _ : nodalPts X × K => Neck.scCylOff 2 δ h0 hmono) 0))
    (fun i : X.nodes × K => formIns (D := D) δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0
      (Neck.spl249_hatProj δ h0 hmono hβ (a i.1)
          (formPair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0 v) -
        formPair δ h0 hmono (o.fst i.1) (o.snd i.1) i.2 0 v)) Finset.univ
  refine (congrArg (v.1 + ·) (h.trans (Finset.sum_eq_zero fun i _ => rfl))).trans (add_zero _)

/-- **The fibre of `K̂` over `a`**: `ρ_a ξ = ξ` exactly when the hat anti-gluing of the pair of `ξ`
vanishes at every node with `a_n ≠ 0`, in all the coordinates. -/
theorem hatProj_eq_self_iff {a : X.nodes → ℂ} (ha : ∀ n, ‖a n‖ < 1 / 2)
    (v : (FormBlocks D K X δ h0 hmono) 0) :
    hatProj δ h0 hmono o hβ a v = v ↔ ∀ (n : X.nodes) (hn : a n ≠ 0) k,
      (Neck.PhiHat 2 δ h0 hmono hβ (Neck.two_le_glLength hn (ha n)) (glTwist (a n)) 0
        (formPair δ h0 hmono (o.fst n) (o.snd n) k 0 v)).2 = 0 := by
  refine ((formInsertion D K δ h0 hmono o hβ).proj_eq_self_iff ha v).trans ?_
  constructor
  · intro h n hn k
    exact (hatProj_two_eq_self_iff δ h0 hmono hβ hn (ha n) _).1 (h (n, k) hn)
  · rintro h ⟨n, k⟩ hn
    exact (hatProj_two_eq_self_iff δ h0 hmono hβ hn (ha n) _).2 (h n hn k)

/-- **Theorem 2.50 for all the nodes at once**: `(a, ξ) ↦ ρ_a ξ` is sc-smooth on
`(B_{1/2})^{#D} ⊕ F`. -/
theorem memoir_theorem_2_50_nodes :
    IsScSmooth (parU (X.nodes → ℂ) (FormBlocks D K X δ h0 hmono) (1 / 2))
      fun p : (parDom (X.nodes → ℂ) (FormBlocks D K X δ h0 hmono)) 0 =>
        hatProj δ h0 hmono o hβ p.1 p.2 :=
  (formInsertion D K δ h0 hmono o hβ).isScSmooth_proj

/-- **The hat splicing on the blocks**, with parameters in `(B_{1/2})^{#D}`. -/
def hatBlockSplicing :
    ScSplicing (ScBanach.const (X.nodes → ℂ)) (FormBlocks D K X δ h0 hmono) univ :=
  (formInsertion D K δ h0 hmono o hβ).splicing

/-- **`F` is invariant under `ρ_a` for `|a| < r`.** -/
def HatInvariant (F : Submodule ℝ ((FormBlocks D K X δ h0 hmono) 0)) (r : ℝ) : Prop :=
  ∀ a : X.nodes → ℂ, ‖a‖ < r → ∀ v ∈ F, hatProj δ h0 hmono o hβ a v ∈ F

variable {δ h0 hmono o hβ}

lemma HatInvariant.closure {F : Submodule ℝ ((FormBlocks D K X δ h0 hmono) 0)} {r : ℝ}
    (h : HatInvariant δ h0 hmono o hβ F r) :
    HatInvariant δ h0 hmono o hβ F.topologicalClosure r := fun a ha _ hv =>
  map_mem_closure (hatProj δ h0 hmono o hβ a).continuous hv fun w hw => h a ha w hw

lemma HatInvariant.mono {F : Submodule ℝ ((FormBlocks D K X δ h0 hmono) 0)} {r r' : ℝ}
    (h : HatInvariant δ h0 hmono o hβ F r) (hr : r' ≤ r) :
    HatInvariant δ h0 hmono o hβ F r' := fun a ha => h a (lt_of_lt_of_le ha hr)

variable {F : Submodule ℝ ((FormBlocks D K X δ h0 hmono) 0)}
  (hF : (FormBlocks D K X δ h0 hmono).IsScSubspace F)
  {r : ℝ} (hr : r ≤ 1 / 2) (hinv : HatInvariant δ h0 hmono o hβ F r)

/-- **The hat splicing on an invariant sc-subspace `F`**, for `|a| < r`. -/
def hatSubspaceSplicing :
    ScSplicing (ScBanach.const (X.nodes → ℂ)) ((FormBlocks D K X δ h0 hmono).ofSubspace hF) univ :=
  (formInsertion D K δ h0 hmono o hβ).restrict hF hr hinv

lemma hatSubspaceSplicing_proj_val {a : X.nodes → ℂ} (ha : ‖a‖ < r)
    (v : ((FormBlocks D K X δ h0 hmono).ofSubspace hF) 0) :
    ((hatSubspaceSplicing hF hr hinv).proj a v).1 = hatProj δ h0 hmono o hβ a v.1 :=
  (formInsertion D K δ h0 hmono o hβ).projOn_val hF hinv ha v

end Blocks

/-! ## 4. The values: formula (2.12) -/

section Formula

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The formula (2.12)** in positive polar coordinates at both points, for the values `Gx`, `Gy`
of the form on `∂_s`: `(β_a²/γ_a) Gx(s, t) - (β_a (1 - β_a)/γ_a) Gy(R - s, ϑ - t)`. -/
def hatFormula (β : ℝ → ℝ) (R ϑ : ℝ) (Gx Gy : ℝ × ℝ → V) : ℝ × ℝ → V :=
  neckFormula β R ϑ 0 Gx fun q => -Gy q

lemma hatFormula_eq_memoir (β : ℝ → ℝ) (R ϑ : ℝ) (Gx Gy : ℝ × ℝ → V) (s t : ℝ) :
    hatFormula β R ϑ Gx Gy (s, t) = (βa β R s ^ 2 / Neck.γa β R s) • Gx (s, t) -
      (βa β R s * (1 - βa β R s) / Neck.γa β R s) • Gy (R - s, ϑ - t) := by
  rw [hatFormula, neckFormula_eq_memoir, smul_zero, zero_add, smul_neg]
  exact (sub_eq_add_neg _ _).symm

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {R ϑ : ℝ} {Gx Gy : ℝ × ℝ → V}

include hβ in
lemma hatFormula_near {p : ℝ × ℝ} (hp : p.1 ≤ R / 2 - 1) : hatFormula β R ϑ Gx Gy p = Gx p :=
  neckFormula_near hβ hp

include hβ in
lemma hatFormula_far {p : ℝ × ℝ} (hp : R / 2 + 1 ≤ p.1) : hatFormula β R ϑ Gx Gy p = 0 :=
  neckFormula_far hβ hp

lemma hatFormula_periodic (hx : ∀ s t, Gx (s, t + 1) = Gx (s, t))
    (hy : ∀ s t, Gy (s, t + 1) = Gy (s, t)) (s t : ℝ) :
    hatFormula β R ϑ Gx Gy (s, t + 1) = hatFormula β R ϑ Gx Gy (s, t) :=
  neckFormula_periodic hx (fun s t => by rw [hy]) s t

lemma hatFormula_map {V' : Type*} [AddCommGroup V'] [Module ℝ V'] (T : V →ₗ[ℝ] V') (p : ℝ × ℝ) :
    T (hatFormula β R ϑ Gx Gy p) =
      hatFormula β R ϑ (fun q => T (Gx q)) (fun q => T (Gy q)) p := by
  rw [hatFormula, neckFormula_map]; simp only [map_zero, map_neg]; rfl

end Formula

section Values

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ)

/-- `w` is the neck block `χ G`. -/
def IsFormNeckBlock {n : ℕ} {d : ℝ} {hd : 0 ≤ d} (G : ℝ × ℝ → ℝ) (w : H n hd) : Prop :=
  (valCLM _ _ w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => Real.smoothTransition p.1 * G p

variable (δ h0 hmono) in
open Neck in
/-- The representative of the component on `ℝ⁺ × S¹` of `π̂_a (f, -g(-s', -t'))`. -/
def hatGlue (R : ℝ) (f g : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) :
    H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) :=
  mulHL _ (m3 hβ R (2 + 0)) (mulHL _ (m1 hβ R (2 + 0)) f +
    mulHL _ (m2 hβ R (2 + 0)) (shH R ϑ (-reflH 0 0 g)))

open Neck in
/-- **The values of `π̂_a` on `F`**: `π̂_a (f, -g(-s', -t')) = (f', -g'(-s', -t'))` with
`f' = hatGlue f g`, `g' = hatGlue g f`. -/
theorem piHatLvl_hatPairOf (f g : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)) :
    piHatLvl 2 δ h0 hmono hβ hR2 ϑ 0 (hatPairOf δ h0 hmono 0 f g) =
      hatPairOf δ h0 hmono 0 (hatGlue δ h0 hmono hβ ϑ R f g) (hatGlue δ h0 hmono hβ ϑ R g f) := by
  have key : ∀ f g : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0),
      (piHatLvl 2 δ h0 hmono hβ hR2 ϑ 0 (hatPairOf δ h0 hmono 0 f g)).1 =
        qPo 2 δ h0 hmono 0 (hatGlue δ h0 hmono hβ ϑ R f g) := by
    intro f g
    change PPh 2 δ h0 hmono hβ hR2 0 (PhiHat 2 δ h0 hmono hβ hR2 ϑ 0
      (hatPairOf δ h0 hmono 0 f g)).1 - WPh 2 δ h0 hmono hβ (R := R) 0 0 = _
    rw [map_zero, sub_zero]; rfl
  have hs : ∀ f g : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0),
      gwIsoFib_swap 2 δ h0 hmono 0 (hatPairOf δ h0 hmono 0 f g) = hatPairOf δ h0 hmono 0 g f := by
    intro f g
    rw [hatPairOf, gwIsoFib_swap_mk, neg_neg, reflH_reflH, map_neg]; rfl
  refine Prod.ext (key f g) ?_
  have h3 := gwIsoFib_piHatLvl_swap (δ := δ) (h0 := h0) (hmono := hmono) hβ hR2 ϑ
    (hatPairOf δ h0 hmono 0 f g)
  rw [hs] at h3
  have h4 := congrArg (gwIsoFib_swap 2 δ h0 hmono 0) h3
  rw [gwIsoFib_swap_swap] at h4
  rw [← h4]
  change -gwIsoFib_rPN 2 δ h0 hmono 0
    (piHatLvl 2 δ h0 hmono hβ hR2 ϑ 0 (hatPairOf δ h0 hmono 0 g f)).1 = _
  rw [key, gwIsoFib_rPN_mk, ← map_neg]; rfl

variable {Gx Gy : ℝ × ℝ → ℝ} {f g : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)}

open Neck in
/-- `-g(-·)` shifted by `(R, ϑ)` has the values `-g(R - s, ϑ - t)`. -/
lemma ae_shift_neg_refl {d : ℝ} {hd : 0 ≤ d} {g : H (2 + 0) hd}
    (hy : ∀ s t, Gy (s, t + 1) = Gy (s, t)) (hg : IsFormNeckBlock Gy g) :
    (valCLM _ _ (shH R ϑ (-reflH 0 0 g)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      -(Real.smoothTransition (R - p.1) * Gy (R - p.1, ϑ - p.2)) := by
  have q1 := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  have q2 := (measurePreserving_rfT 0 0).quasiMeasurePreserving
  have e0 : (valCLM _ _ (shH R ϑ (-reflH 0 0 g)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => -(valCLM _ _ (shH R ϑ (reflH 0 0 g)) : ℝ × ℝ → ℝ) p := by
    rw [map_neg, map_neg]; exact Lp.coeFn_neg _
  filter_upwards [e0, val_shH R ϑ (reflH 0 0 g), q1.ae (val_reflH 0 0 g), q1.ae (q2.ae hg)]
    with p h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  obtain ⟨k, hk⟩ := rot_int ϑ p.2
  obtain ⟨l, hl⟩ := rot_int' 0 (rot ϑ p.2)
  have e1 : (rfT 0 0 (Neck.shT R ϑ p)).1 = R - p.1 := by simp only [rfT, Neck.shT]; ring
  have e2 : (rfT 0 0 (Neck.shT R ϑ p)).2 = (ϑ - p.2) + ((l - k : ℤ) : ℝ) := by
    simp only [rfT, Neck.shT]; rw [hl, hk]; push_cast; ring
  have e3 : rfT 0 0 (Neck.shT R ϑ p) = (R - p.1, (ϑ - p.2) + ((l - k : ℤ) : ℝ)) := Prod.ext e1 e2
  have hp : Function.Periodic (fun t => Gy (R - p.1, t)) 1 := fun t => hy _ t
  have hp' : Gy (R - p.1, (ϑ - p.2) + ((l - k : ℤ) : ℝ)) = Gy (R - p.1, ϑ - p.2) := by
    simpa using (hp.int_mul (l - k)) (ϑ - p.2)
  rw [e3, hp']

include hβ in
open Neck in
/-- **The neck block after the projection**: adding `χ (f' - f)` to `f = χ Gx` gives `χ Gx'`. -/
theorem isFormNeckBlock_hatFormula (hR : 4 ≤ R) (hy : ∀ s t, Gy (s, t + 1) = Gy (s, t))
    (hf : IsFormNeckBlock Gx f) (hg : IsFormNeckBlock Gy g) :
    IsFormNeckBlock (hatFormula β R ϑ Gx Gy)
      (f + mulHL _ (mult_reinsCut 0 (2 + 0)) (hatGlue δ h0 hmono hβ ϑ R f g - f)) := by
  set G := shH R ϑ (-reflH 0 0 g) with hG
  set w1 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) := mulHL _ (m1 hβ R (2 + 0)) f with hw1
  set w2 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) := mulHL _ (m2 hβ R (2 + 0)) G with hw2
  have hbg : hatGlue δ h0 hmono hβ ϑ R f g = mulHL _ (m3 hβ R (2 + 0)) (w1 + w2) := rfl
  rw [hbg]
  set w3 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) := mulHL _ (m3 hβ R (2 + 0)) (w1 + w2) with hw3
  set w5 : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) :=
    mulHL _ (mult_reinsCut 0 (2 + 0)) (w3 - f) with hw5
  unfold IsFormNeckBlock
  rw [map_add]
  have a2 := Lp.coeFn_sub (valCLM _ _ w3) (valCLM _ _ f)
  rw [← map_sub] at a2
  have a3 := Lp.coeFn_add (valCLM _ _ w1) (valCLM _ _ w2)
  rw [← map_add] at a3
  filter_upwards [Lp.coeFn_add (valCLM _ _ f) (valCLM _ _ w5), a2, a3,
    val_mulHL _ (mult_reinsCut 0 (2 + 0)) (w3 - f), val_mulHL _ (m3 hβ R (2 + 0)) (w1 + w2),
    val_mulHL _ (m1 hβ R (2 + 0)) f, val_mulHL _ (m2 hβ R (2 + 0)) G, hf,
    ae_shift_neg_refl (R := R) ϑ hy hg] with p h1 h2 h3 h4 h5 h7 h8 h11 h12
  rw [h1, Pi.add_apply, h4, h2, Pi.sub_apply, h5, h3, Pi.add_apply, h7, h8, h11, h12]
  have hC : reinsCut 0 p.1 = Real.smoothTransition p.1 := by simp [reinsCut]
  rw [hC, hatFormula, neckFormula]
  simp only [smul_eq_mul]
  rcases le_or_gt p.1 0 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos hs]; ring
  rcases le_or_gt (R / 2 + 1) p.1 with hs2 | hs2
  · have h1s : Real.smoothTransition p.1 = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [βa_zero hβ hs2, F3_zero, h1s]; ring
  have h2s : Real.smoothTransition (R - p.1) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [h2s]
  rcases le_or_gt 1 p.1 with hs1 | hs1
  · rw [Real.smoothTransition.one_of_one_le hs1]; ring
  · have hb : βa β R p.1 = 1 := βa_one hβ (by linarith)
    have h3' : F3 1 = 1 := by norm_num [F3]
    rw [hb, h3']; ring

end Values

/-! ## 5. The neck blocks of `ρ_a ξ` -/

section NeckBlocks

variable {D K : Type} [Fintype D] [Fintype K] {m : ℕ} {X : NodalSurface m}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {o : NodeOrder X} {β : ℝ → ℝ}
  {hβ : IsCutoff β}

/-- The difference `π̂_{a_n}(P_{n,k} v) - P_{n,k} v`. -/
def formDiff (hβ : IsCutoff β) (x y : nodalPts X) (k : K) (a : ℂ)
    (v : (FormBlocks D K X δ h0 hmono) 0) : (Neck.scFHat 2 δ h0 hmono) 0 :=
  Neck.spl249_hatProj δ h0 hmono hβ a (formPair δ h0 hmono x y k 0 v) -
    formPair δ h0 hmono x y k 0 v

/-- The neck blocks at the first point of a node. -/
lemma hatProj_fst_block (a : X.nodes → ℂ) (v : (FormBlocks D K X δ h0 hmono) 0) (n : X.nodes)
    (k : K) :
    formNeck (hatProj δ h0 hmono o hβ a v) (o.fst n) k = formNeck v (o.fst n) k +
      hatLiftX δ h0 hmono 0 (formDiff hβ (o.fst n) (o.snd n) k (a n) v).1 := by
  rw [hatProj_apply]
  let T := formNeckL (D := D) δ h0 hmono 0 (o.fst n) k
  refine (map_add T _ _).trans (congrArg (T v + ·) ?_)
  rw [map_sum, Finset.sum_eq_single (n, k)]
  · exact formInsL_x (D := D) δ h0 hmono 0 (o.fst n) (o.snd n) k _
  · rintro ⟨n', k'⟩ - hne
    refine formInsL_other (D := D) δ h0 hmono 0 (j := (o.fst n, k)) ?_ ?_ _
    · intro h
      by_cases hn : n = n'
      · subst hn; exact hne (Prod.ext rfl (congrArg Prod.snd h).symm)
      · exact o.fst_ne_fst hn (congrArg Prod.fst h)
    · intro h
      by_cases hn : n = n'
      · subst hn; exact o.fst_ne_snd n (congrArg Prod.fst h)
      · exact o.fst_ne_snd' hn (congrArg Prod.fst h)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The neck blocks at the second point of a node. -/
lemma hatProj_snd_block (a : X.nodes → ℂ) (v : (FormBlocks D K X δ h0 hmono) 0) (n : X.nodes)
    (k : K) :
    formNeck (hatProj δ h0 hmono o hβ a v) (o.snd n) k = formNeck v (o.snd n) k +
      hatLiftY δ h0 hmono 0 (formDiff hβ (o.fst n) (o.snd n) k (a n) v).2 := by
  rw [hatProj_apply]
  let T := formNeckL (D := D) δ h0 hmono 0 (o.snd n) k
  refine (map_add T _ _).trans (congrArg (T v + ·) ?_)
  rw [map_sum, Finset.sum_eq_single (n, k)]
  · exact formInsL_y (D := D) δ h0 hmono 0 (o.fst_ne_snd n) k _
  · rintro ⟨n', k'⟩ - hne
    refine formInsL_other (D := D) δ h0 hmono 0 (j := (o.snd n, k)) ?_ ?_ _
    · intro h
      by_cases hn : n = n'
      · subst hn; exact o.fst_ne_snd n (congrArg Prod.fst h).symm
      · exact o.fst_ne_snd' (Ne.symm hn) (congrArg Prod.fst h).symm
    · intro h
      by_cases hn : n = n'
      · subst hn; exact hne (Prod.ext rfl (congrArg Prod.snd h).symm)
      · exact o.snd_ne_snd hn (congrArg Prod.fst h)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **At a node with `a_n = 0` the neck blocks are not changed.** -/
theorem hatProj_neck_zero {a : X.nodes → ℂ} {n : X.nodes} (hn : a n = 0)
    (v : (FormBlocks D K X δ h0 hmono) 0) (k : K) :
    formNeck (hatProj δ h0 hmono o hβ a v) (o.fst n) k = formNeck v (o.fst n) k ∧
    formNeck (hatProj δ h0 hmono o hβ a v) (o.snd n) k = formNeck v (o.snd n) k := by
  have h : formDiff hβ (o.fst n) (o.snd n) k (a n) v = 0 := by
    rw [formDiff, hn]; simp [Neck.spl249_hatProj]
  constructor
  · rw [hatProj_fst_block, h]
    exact (congrArg (_ + ·) (map_zero (hatLiftX δ h0 hmono 0))).trans (add_zero _)
  · rw [hatProj_snd_block, h]
    exact (congrArg (_ + ·) (map_zero (hatLiftY δ h0 hmono 0))).trans (add_zero _)

open Neck in
/-- **The neck blocks of `ρ_a ξ`**, (2.12): if the blocks at the nodal pair are `χ Gx` and `χ Gy`,
those of `ρ_a ξ` are given by `hatFormula`, at both points in the same form. -/
theorem hatProj_neck {a : X.nodes → ℂ} {n : X.nodes} (hn : a n ≠ 0) (ha : ‖a n‖ < 1 / 2)
    {v : (FormBlocks D K X δ h0 hmono) 0} {k : K} {Gx Gy : ℝ × ℝ → ℝ}
    (hx : ∀ s t, Gx (s, t + 1) = Gx (s, t)) (hy : ∀ s t, Gy (s, t + 1) = Gy (s, t))
    (hvx : IsFormNeckBlock Gx (formNeck v (o.fst n) k))
    (hvy : IsFormNeckBlock Gy (formNeck v (o.snd n) k)) :
    IsFormNeckBlock (hatFormula β (glLength (a n)) (glTwist (a n)) Gx Gy)
      (formNeck (hatProj δ h0 hmono o hβ a v) (o.fst n) k) ∧
    IsFormNeckBlock (hatFormula β (glLength (a n)) (glTwist (a n)) Gy Gx)
      (formNeck (hatProj δ h0 hmono o hβ a v) (o.snd n) k) := by
  have hR4 : 4 ≤ glLength (a n) := (four_lt_glLength hn ha).le
  have hR2 : 2 ≤ glLength (a n) := by linarith
  set f := formNeck v (o.fst n) k with hf
  set g := formNeck v (o.snd n) k with hg
  have hD : formDiff hβ (o.fst n) (o.snd n) k (a n) v =
      hatPairOf δ h0 hmono 0 (hatGlue δ h0 hmono hβ (glTwist (a n)) (glLength (a n)) f g)
          (hatGlue δ h0 hmono hβ (glTwist (a n)) (glLength (a n)) g f) -
        hatPairOf δ h0 hmono 0 f g := by
    have e : spl249_hatProj δ h0 hmono hβ (a n) =
        piHatLvl 2 δ h0 hmono hβ hR2 (glTwist (a n)) 0 := dif_pos (And.intro hn ha)
    rw [formDiff, formPair_apply, e, piHatLvl_hatPairOf]
  have h1 := isFormNeckBlock_hatFormula (δ := δ) (h0 := h0) (hmono := hmono) hβ (glTwist (a n))
    hR4 hy hvx hvy
  have h2 := isFormNeckBlock_hatFormula (δ := δ) (h0 := h0) (hmono := hmono) hβ (glTwist (a n))
    hR4 hx hvy hvx
  constructor
  · rw [hatProj_fst_block, hD]
    exact h1
  · rw [hatProj_snd_block, hD]
    have e : ∀ p q : H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0),
        -mulHL _ (mult_reinsCut 0 (2 + 0)) (reflH 0 0 (-reflH 0 0 p - -reflH 0 0 q)) =
          mulHL _ (mult_reinsCut 0 (2 + 0)) (p - q) := fun p q => by
      rw [neg_sub_neg, map_sub, reflH_reflH, reflH_reflH, ← map_neg, neg_sub]
    rw [← e] at h2
    exact h2

/-- Blocks with the same values are equal. -/
lemma IsFormNeckBlock.unique {n : ℕ} {d : ℝ} {hd : 0 ≤ d} {G : ℝ × ℝ → ℝ} {w w' : H n hd}
    (h : IsFormNeckBlock G w) (h' : IsFormNeckBlock G w') : w = w' :=
  valCLM_injective (Lp.ext (h.trans h'.symm))

/-- **`ρ_a` does not depend on the order of the nodal pairs**, on the tuples whose neck blocks are
of the form `χ G` with `1`-periodic `G`. -/
theorem hatProj_order (o' : NodeOrder X) {a : X.nodes → ℂ} (ha : ∀ n, ‖a n‖ < 1 / 2)
    {v : (FormBlocks D K X δ h0 hmono) 0} {G : nodalPts X → K → ℝ × ℝ → ℝ}
    (hG : ∀ x k s t, G x k (s, t + 1) = G x k (s, t))
    (hv : ∀ x k, IsFormNeckBlock (G x k) (formNeck v x k)) :
    hatProj δ h0 hmono o hβ a v = hatProj δ h0 hmono o' hβ a v := by
  -- the neck blocks in terms of the pair, for every order
  have key : ∀ (o : NodeOrder X) (n : X.nodes) (x y : nodalPts X),
      (x = o.fst n ∧ y = o.snd n ∨ x = o.snd n ∧ y = o.fst n) → ∀ k,
      (a n = 0 → formNeck (hatProj δ h0 hmono o hβ a v) x k = formNeck v x k) ∧
      (a n ≠ 0 → IsFormNeckBlock (hatFormula β (glLength (a n)) (glTwist (a n)) (G x k) (G y k))
        (formNeck (hatProj δ h0 hmono o hβ a v) x k)) := by
    rintro o n x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) k
    · exact ⟨fun h => (hatProj_neck_zero h v k).1, fun h =>
        (hatProj_neck h (ha n) (hG _ k) (hG _ k) (hv _ k) (hv _ k)).1⟩
    · exact ⟨fun h => (hatProj_neck_zero h v k).2, fun h =>
        (hatProj_neck h (ha n) (hG _ k) (hG _ k) (hv _ k) (hv _ k)).2⟩
  refine Prod.ext ((hatProj_fst δ h0 hmono o hβ a v).trans (hatProj_fst δ h0 hmono o' hβ a v).symm)
    (funext fun ⟨x, k⟩ => ?_)
  change formNeck (hatProj δ h0 hmono o hβ a v) x k = formNeck (hatProj δ h0 hmono o' hβ a v) x k
  obtain ⟨n, hn⟩ := o.exists_eq x
  have hx : x.1 ∈ n.1 := by
    rcases hn with rfl | rfl
    · exact o.fst_mem n
    · exact o.snd_mem n
  have hor : ∀ o : NodeOrder X, x = o.fst n ∧ partner x = o.snd n ∨
      x = o.snd n ∧ partner x = o.fst n := by
    intro o
    obtain ⟨n', hn'⟩ := o.exists_eq x
    have hnn : n' = n := by
      rcases hn' with h | h
      · exact NodeOrder.node_unique (h ▸ o.fst_mem n') hx
      · exact NodeOrder.node_unique (h ▸ o.snd_mem n') hx
    subst hnn
    have hp : ∀ y : nodalPts X, s(x.1, y.1) ∈ X.nodes → partner x = y := fun y h =>
      (mem_nodes_iff.1 h).symm
    rcases hn' with h | h
    · exact Or.inl ⟨h, hp _ (h ▸ o.mem_nodes n')⟩
    · exact Or.inr ⟨h, hp _ (by rw [Sym2.eq_swap, h]; exact o.mem_nodes n')⟩
  by_cases h0' : a n = 0
  · rw [(key o n x _ (hor o) k).1 h0', (key o' n x _ (hor o') k).1 h0']
  · exact ((key o n x _ (hor o) k).2 h0').unique ((key o' n x _ (hor o') k).2 h0')

end NeckBlocks

end GWMemoir.General
