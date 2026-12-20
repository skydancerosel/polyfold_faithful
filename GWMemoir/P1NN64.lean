import GWMemoir.P1NN61
import GWMemoir.P1NN63
import GWMemoir.SobolevCompNCkSc
import GWMemoir.LinearCR
import GWMemoir.Fibres

/-!
# The target change in the neck: the nonlinear maps on each level

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 (2), (3) and
Thm 5.7 (pp. 107, 164–169: the composition with smooth functions on `H^{3+m,δ_m}(ℝ × S¹)`), for
the transitions between two ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` (Lemmas 3.14–3.17,
Prop 3.12, Thm 3.13).

Let `G : ℝ² → ℝ²` be smooth (the reading of a change of target chart) and `β` a gluing cut-off.
A node pair is represented on the whole cylinder by `ξ = (c, u, v)` per real coordinate, with the
asymptotic constant `c` and `u`, `v ∈ H^{3+m,δ_m}(ℝ × S¹)`.  This file gives the two
`a`-independent nonlinear maps of the construction and shows that they are **sc-smooth**:

* `p1ndtS` (**the sidewise target change**):
  `(c, u, v) ↦ (G(c), G(c + u) − G(c), G(c + v) − G(c))` on `D₂ = (ℝ ⊕ H ⊕ H)²`
  (`p1ndt_isScSmooth_S`);
* `p1ndtM` (**the window map**):
  `(c, (ŵ, û, v̂)) ↦ χ(σ) Σ_{i,j} ŵ_i ŵ_j B_{ij}(b(σ), c + v̂ + b(û − v̂), û − v̂)` with
  `b = βψ`, the coefficients `B_{ij}` of `GWMemoir.P1NN61` for each coordinate of `G`
  (`p1ndt_isScSmooth_M`).

Both are compositions `(c, r) ↦ F(c + r) − F(c)` of `GWMemoir.SobolevCompNCk` on every level,
with the cut-offs `χ`, `βψ` entering as fixed test functions; they commute with the inclusions
of the levels, so `IsScSmooth.of_contDiffOn_levels` applies.  The values
(`p1ndt_val_S_fst` etc., `p1ndt_val_M`) are recorded for the glued identity.
-/

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Pairs and the pointwise function -/

section Pointwise

/-- `(a, b) ∈ ℝ²`. -/
def p1ndtV {X : Type*} (a b : X) : Fin 2 → X := ![a, b]

@[simp] lemma p1ndtV_zero {X : Type*} (a b : X) : p1ndtV a b 0 = a := rfl
@[simp] lemma p1ndtV_one {X : Type*} (a b : X) : p1ndtV a b 1 = b := rfl

lemma p1ndt_contDiff_V {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : E → X}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun x => p1ndtV (f x) (g x) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact hf
  · exact hg

variable (G : (Fin 2 → ℝ) → (Fin 2 → ℝ))

/-- **The pointwise window function** for the coordinate `k` of `G`, of
`z = (y, b, ŵ₀, ŵ₁, c₀, c₁, û₀, û₁, v̂₀, v̂₁)`:
`y Σ_{i,j} ŵ_i ŵ_j B_{ij}(b, c + v̂ + b(û − v̂), û − v̂)`. -/
def p1ndtFt (k : Fin 2) (z : Fin 10 → ℝ) : ℝ :=
  z 0 * ∑ i, ∑ j, p1ndtV (z 2) (z 3) i * p1ndtV (z 2) (z 3) j *
    p1ndtB (fun x => G x k) i j ((z 1, p1ndtV (z 4) (z 5) + p1ndtV (z 8) (z 9) +
      z 1 • (p1ndtV (z 6) (z 7) - p1ndtV (z 8) (z 9))), p1ndtV (z 6) (z 7) - p1ndtV (z 8) (z 9))

variable {G}

lemma p1ndt_contDiff_Ft (hG : ContDiff ℝ ∞ G) (k : Fin 2) : ContDiff ℝ ∞ (p1ndtFt G k) := by
  have hGk : ContDiff ℝ ∞ fun x => G x k := contDiff_pi.1 hG k
  have hz : ∀ l : Fin 10, ContDiff ℝ ∞ fun z : Fin 10 → ℝ => z l := fun l => contDiff_apply ℝ ℝ l
  have hw := p1ndt_contDiff_V (hz 2) (hz 3)
  have hc := p1ndt_contDiff_V (hz 4) (hz 5)
  have hu := p1ndt_contDiff_V (hz 6) (hz 7)
  have hv := p1ndt_contDiff_V (hz 8) (hz 9)
  unfold p1ndtFt
  refine (hz 0).mul (ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_)
  refine (((contDiff_pi.1 hw i).mul (contDiff_pi.1 hw j))).mul ?_
  refine (p1ndt_contDiff_B hGk i j).comp ?_
  exact ((hz 1).prodMk ((hc.add hv).add ((hz 1).smul (hu.sub hv)))).prodMk (hu.sub hv)

/-- The base point `(0, 0, 0, 0, c₀, c₁, 0, 0, 0, 0)`. -/
def p1ndtCt (c : Fin 2 → ℝ) : Fin 10 → ℝ := ![0, 0, 0, 0, c 0, c 1, 0, 0, 0, 0]

lemma p1ndt_contDiff_Ct : ContDiff ℝ ∞ p1ndtCt := by
  refine contDiff_pi.2 fun l => ?_
  fin_cases l <;> simp [p1ndtCt] <;> first | exact contDiff_const | exact contDiff_apply ℝ ℝ _

lemma p1ndt_Ft_Ct (k : Fin 2) (c : Fin 2 → ℝ) : p1ndtFt G k (p1ndtCt c) = 0 := by
  simp [p1ndtFt, p1ndtCt]

end Pointwise

/-! ## 2. The spaces -/

section Spaces

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- One real coordinate of a node pair: `(c, u, v)`. -/
abbrev p1ndtE1 : ScBanach := (ScBanach.const ℝ).prod ((Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3))

/-- **Node pairs in `ℝ²`**: `D₂ = (ℝ ⊕ H ⊕ H)²`. -/
abbrev p1ndtD2 : ScBanach := (p1ndtE1 δ h0 hmono).prod (p1ndtE1 δ h0 hmono)

/-- One coordinate of the window inputs `(ŵ, û, v̂)`. -/
abbrev p1ndtW1 : ScBanach := (Zs δ h0 hmono 3).prod ((Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3))

/-- The window inputs in `ℝ²`. -/
abbrev p1ndtW2 : ScBanach := (p1ndtW1 δ h0 hmono).prod (p1ndtW1 δ h0 hmono)

/-- The domain of the window map: `ℝ² ⊕ W₂`. -/
abbrev p1ndtMD : ScBanach := (ScBanach.const (Fin 2 → ℝ)).prod (p1ndtW2 δ h0 hmono)

/-- `H²`. -/
abbrev p1ndtZ2 : ScBanach := (Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3)

end Spaces

/-! ## 3. The fixed test functions -/

section Tests

variable {β : ℝ → ℝ}

lemma p1ndt_isTest_chi : IsTest fun x : ℝ × ℝ => p1ndtChi x.1 :=
  isTest_of_s p1ndt_chi_spec.1 (R := 1 + 2) p1ndt_chi_spec.2.1

lemma p1ndt_isTest_b (hβ : IsCutoff β) : IsTest fun x : ℝ × ℝ => β x.1 * p1ndtPsi x.1 :=
  isTest_of_s (hβ.smooth.mul p1ndt_psi_spec.1) (R := 3 + 2)
    fun s hs => by rw [p1ndt_psi_spec.2.1 s hs, mul_zero]

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

local notation "hdm" m => δ_nonneg δ h0 hmono m

lemma p1ndt_toBase_test {φ : ℝ × ℝ → ℝ} (hφ : IsTest φ) (m : ℕ) :
    (Zs δ h0 hmono 3).toBase m (toH (3 + m) (hdm m) hφ) = toH (3 + 0) (hdm 0) hφ := by
  refine H_ext_ae ?_
  have e := val_toBaseOff 3 δ h0 hmono m (toH (3 + m) (hdm m) hφ)
  filter_upwards [val_toH (m := 3 + m) (hδ := hdm m) hφ, val_toH (m := 3 + 0) (hδ := hdm 0) hφ]
    with x h1 h2
  erw [e]
  rw [h1, h2]

lemma p1ndt_toBase_zero (m : ℕ) :
    (Zs δ h0 hmono 3).toBase m (0 : (Zs δ h0 hmono 3) m) = 0 := map_zero _

/-- The shifted composition commutes with the inclusions of the levels. -/
lemma p1ndt_toBase_shift (m : ℕ) {N : ℕ} {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (c : Fin N → ℝ) (R : Fin N → H (3 + m) (hdm m)) :
    (Zs δ h0 hmono 3).toBase m
        (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (hdm m) hF c R) =
      SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + 0) (hdm 0) hF c
        (fun i => (Zs δ h0 hmono 3).toBase m (R i)) := by
  refine SobCompN.sobCompN_eq_compShift (by omega : 3 ≤ 3 + 0) (hdm 0) hF ?_
  have e1 := val_toBaseOff 3 δ h0 hmono m
    (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (hdm m) hF c R)
  have e2 : ∀ i, H.val ((Zs δ h0 hmono 3).toBase m (R i)) = H.val (R i) := fun i =>
    val_toBaseOff 3 δ h0 hmono m (R i)
  filter_upwards [SobCompN.sobCompN_val_compShift (by omega : 3 ≤ 3 + m) (hdm m) hF c R]
    with x hx
  have e3 : (fun i => (H.val ((Zs δ h0 hmono 3).toBase m (R i)) : ℝ × ℝ → ℝ) x) =
      fun i => (H.val (R i) : ℝ × ℝ → ℝ) x := funext fun i => by rw [e2 i]
  erw [e1]
  rw [hx, e3]

end Tests

/-! ## 4. The sidewise target change -/

section Side

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

include hG in
lemma p1ndt_contDiff_Gk (k : Fin 2) : ContDiff ℝ ∞ fun x => G x k := contDiff_pi.1 hG k

/-- The constants `(c₀, c₁)` of a node pair. -/
def p1ndtCv (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) : Fin 2 → ℝ := p1ndtV ξ.1.1 ξ.2.1

/-- The plus sides `(u₀, u₁)`. -/
def p1ndtUv (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) : Fin 2 → H (3 + m) (hdm m) :=
  p1ndtV ξ.1.2.1 ξ.2.2.1

/-- The minus sides `(v₀, v₁)`. -/
def p1ndtVv (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) : Fin 2 → H (3 + m) (hdm m) :=
  p1ndtV ξ.1.2.2 ξ.2.2.2

/-- One coordinate of the sidewise target change. -/
def p1ndtSk (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) (k : Fin 2) : (p1ndtE1 δ h0 hmono) m :=
  (G (p1ndtCv δ h0 hmono m ξ) k,
    (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (hdm m) (p1ndt_contDiff_Gk hG k)
      (p1ndtCv δ h0 hmono m ξ) (p1ndtUv δ h0 hmono m ξ),
     SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (hdm m) (p1ndt_contDiff_Gk hG k)
      (p1ndtCv δ h0 hmono m ξ) (p1ndtVv δ h0 hmono m ξ)))

/-- **The sidewise target change on level `m`**. -/
def p1ndtSLvl (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) : (p1ndtD2 δ h0 hmono) m :=
  (p1ndtSk hG δ h0 hmono m ξ 0, p1ndtSk hG δ h0 hmono m ξ 1)

/-- **The sidewise target change** `(c, u, v) ↦ (G(c), G(c + u) − G(c), G(c + v) − G(c))`. -/
abbrev p1ndtS : (p1ndtD2 δ h0 hmono) 0 → (p1ndtD2 δ h0 hmono) 0 := p1ndtSLvl hG δ h0 hmono 0

lemma p1ndt_contDiff_Cv (m : ℕ) : ContDiff ℝ ∞ (p1ndtCv δ h0 hmono m) :=
  p1ndt_contDiff_V (contDiff_fst.comp contDiff_fst) (contDiff_fst.comp contDiff_snd)

lemma p1ndt_contDiff_Uv (m : ℕ) : ContDiff ℝ ∞ (p1ndtUv δ h0 hmono m) :=
  p1ndt_contDiff_V (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))

lemma p1ndt_contDiff_Vv (m : ℕ) : ContDiff ℝ ∞ (p1ndtVv δ h0 hmono m) :=
  p1ndt_contDiff_V (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))

lemma p1ndt_contDiff_shiftComp (m : ℕ) {N : ℕ} {F : (Fin N → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → Fin N → ℝ}
    {r : E → Fin N → H (3 + m) (hdm m)} (hc : ContDiff ℝ ∞ c) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ fun x => SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (hdm m) hF
      (c x) (r x) :=
  ContDiff.comp (g := fun z : (Fin N → ℝ) × (Fin N → H (3 + m) (hdm m)) =>
      SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (hdm m) hF z.1 z.2)
    (f := fun x => (c x, r x))
    (SobCompNC1.sobCompNCk_shift_contDiff (by omega : 3 ≤ 3 + m) (hdm m) hF) (hc.prodMk hr)

lemma p1ndt_contDiff_Sk (m : ℕ) (k : Fin 2) :
    ContDiff ℝ ∞ fun ξ => p1ndtSk hG δ h0 hmono m ξ k :=
  (((p1ndt_contDiff_Gk hG k).comp (p1ndt_contDiff_Cv δ h0 hmono m))).prodMk
    ((p1ndt_contDiff_shiftComp δ h0 hmono m (p1ndt_contDiff_Gk hG k)
      (p1ndt_contDiff_Cv δ h0 hmono m) (p1ndt_contDiff_Uv δ h0 hmono m)).prodMk
     (p1ndt_contDiff_shiftComp δ h0 hmono m (p1ndt_contDiff_Gk hG k)
      (p1ndt_contDiff_Cv δ h0 hmono m) (p1ndt_contDiff_Vv δ h0 hmono m)))

theorem p1ndt_contDiff_SLvl (m : ℕ) : ContDiff ℝ ∞ (p1ndtSLvl hG δ h0 hmono m) :=
  (p1ndt_contDiff_Sk hG δ h0 hmono m 0).prodMk (p1ndt_contDiff_Sk hG δ h0 hmono m 1)

lemma p1ndtE1_toBase (m : ℕ) (x : (p1ndtE1 δ h0 hmono) m) :
    (p1ndtE1 δ h0 hmono).toBase m x =
      (x.1, ((Zs δ h0 hmono 3).toBase m x.2.1, (Zs δ h0 hmono 3).toBase m x.2.2)) := by
  change ((ScBanach.const ℝ).prod ((Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3))).toBase m x = _
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]

lemma p1ndtD2_toBase (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) :
    (p1ndtD2 δ h0 hmono).toBase m ξ =
      ((ξ.1.1, ((Zs δ h0 hmono 3).toBase m ξ.1.2.1, (Zs δ h0 hmono 3).toBase m ξ.1.2.2)),
       (ξ.2.1, ((Zs δ h0 hmono 3).toBase m ξ.2.2.1, (Zs δ h0 hmono 3).toBase m ξ.2.2.2))) := by
  change (((p1ndtE1 δ h0 hmono).prod (p1ndtE1 δ h0 hmono)).toBase m ξ) = _
  rw [ScBanach.prod_toBase, p1ndtE1_toBase, p1ndtE1_toBase]

lemma p1ndt_toBase_Cv (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) :
    p1ndtCv δ h0 hmono 0 ((p1ndtD2 δ h0 hmono).toBase m ξ) = p1ndtCv δ h0 hmono m ξ := by
  rw [p1ndtD2_toBase]; rfl

lemma p1ndt_toBase_Uv (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) :
    p1ndtUv δ h0 hmono 0 ((p1ndtD2 δ h0 hmono).toBase m ξ) =
      fun i => (Zs δ h0 hmono 3).toBase m (p1ndtUv δ h0 hmono m ξ i) := by
  rw [p1ndtD2_toBase]; funext i; fin_cases i <;> rfl

lemma p1ndt_toBase_Vv (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) :
    p1ndtVv δ h0 hmono 0 ((p1ndtD2 δ h0 hmono).toBase m ξ) =
      fun i => (Zs δ h0 hmono 3).toBase m (p1ndtVv δ h0 hmono m ξ i) := by
  rw [p1ndtD2_toBase]; funext i; fin_cases i <;> rfl

lemma p1ndt_toBase_Sk (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) (k : Fin 2) :
    (p1ndtE1 δ h0 hmono).toBase m (p1ndtSk hG δ h0 hmono m ξ k) =
      p1ndtSk hG δ h0 hmono 0 ((p1ndtD2 δ h0 hmono).toBase m ξ) k := by
  rw [p1ndtE1_toBase]
  simp only [p1ndtSk]
  rw [p1ndt_toBase_shift, p1ndt_toBase_shift, p1ndt_toBase_Cv, p1ndt_toBase_Uv,
    p1ndt_toBase_Vv]

theorem p1ndt_toBase_SLvl (m : ℕ) (ξ : (p1ndtD2 δ h0 hmono) m) :
    (p1ndtD2 δ h0 hmono).toBase m (p1ndtSLvl hG δ h0 hmono m ξ) =
      p1ndtSLvl hG δ h0 hmono 0 ((p1ndtD2 δ h0 hmono).toBase m ξ) := by
  rw [ScBanach.prod_toBase]
  exact Prod.ext (p1ndt_toBase_Sk hG δ h0 hmono m ξ 0) (p1ndt_toBase_Sk hG δ h0 hmono m ξ 1)

lemma levelMap_p1ndtS (m : ℕ) :
    levelMap (p1ndtS hG δ h0 hmono) m = p1ndtSLvl hG δ h0 hmono m :=
  funext fun ξ => levelMap_eq_of_toBase_eq (p1ndt_toBase_SLvl hG δ h0 hmono m ξ)

/-- **The sidewise target change is sc-smooth.** -/
theorem p1ndt_isScSmooth_S :
    IsScSmooth (E := p1ndtD2 δ h0 hmono) (F := p1ndtD2 δ h0 hmono) univ (p1ndtS hG δ h0 hmono) :=
  IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m ξ _ => ⟨p1ndtSLvl hG δ h0 hmono m ξ, p1ndt_toBase_SLvl hG δ h0 hmono m ξ⟩)
    fun m => by
      rw [levelMap_p1ndtS]
      exact (p1ndt_contDiff_SLvl hG δ h0 hmono m).contDiffOn

end Side

/-! ## 5. The window map -/

section Window

variable {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G)
  {β : ℝ → ℝ} (hβ : IsCutoff β) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "hdm" m => δ_nonneg δ h0 hmono m

/-- The inputs `(χ, βψ, ŵ₀, ŵ₁, 0, 0, û₀, û₁, v̂₀, v̂₁)` on level `m`. -/
def p1ndtRt (m : ℕ) (W : (p1ndtW2 δ h0 hmono) m) : Fin 10 → H (3 + m) (hdm m) :=
  ![toH (3 + m) (hdm m) p1ndt_isTest_chi, toH (3 + m) (hdm m) (p1ndt_isTest_b hβ),
    W.1.1, W.2.1, 0, 0, W.1.2.1, W.2.2.1, W.1.2.2, W.2.2.2]

lemma p1ndt_contDiff_Rt (m : ℕ) : ContDiff ℝ ∞ (p1ndtRt hβ δ h0 hmono m) := by
  refine contDiff_pi.2 fun l => ?_
  fin_cases l <;> simp [p1ndtRt] <;> first
    | exact contDiff_const
    | fun_prop

/-- **The window map on level `m`**: for each coordinate `k`,
`χ Σ_{i,j} ŵ_i ŵ_j B^k_{ij}(βψ, c + v̂ + βψ(û − v̂), û − v̂)`. -/
def p1ndtMLvl (m : ℕ) (q : (p1ndtMD δ h0 hmono) m) : (p1ndtZ2 δ h0 hmono) m :=
  (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (hdm m) (p1ndt_contDiff_Ft hG 0)
      (p1ndtCt q.1) (p1ndtRt hβ δ h0 hmono m q.2),
    SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (hdm m) (p1ndt_contDiff_Ft hG 1)
      (p1ndtCt q.1) (p1ndtRt hβ δ h0 hmono m q.2))

/-- **The window map** on level `0`. -/
abbrev p1ndtM : (p1ndtMD δ h0 hmono) 0 → (p1ndtZ2 δ h0 hmono) 0 := p1ndtMLvl hG hβ δ h0 hmono 0

theorem p1ndt_contDiff_MLvl (m : ℕ) : ContDiff ℝ ∞ (p1ndtMLvl hG hβ δ h0 hmono m) :=
  (p1ndt_contDiff_shiftComp δ h0 hmono m (p1ndt_contDiff_Ft hG 0)
      (p1ndt_contDiff_Ct.comp contDiff_fst)
      ((p1ndt_contDiff_Rt hβ δ h0 hmono m).comp contDiff_snd)).prodMk
    (p1ndt_contDiff_shiftComp δ h0 hmono m (p1ndt_contDiff_Ft hG 1)
      (p1ndt_contDiff_Ct.comp contDiff_fst)
      ((p1ndt_contDiff_Rt hβ δ h0 hmono m).comp contDiff_snd))

lemma p1ndtW2_toBase (m : ℕ) (W : (p1ndtW2 δ h0 hmono) m) :
    (p1ndtW2 δ h0 hmono).toBase m W =
      (((Zs δ h0 hmono 3).toBase m W.1.1, ((Zs δ h0 hmono 3).toBase m W.1.2.1,
        (Zs δ h0 hmono 3).toBase m W.1.2.2)),
       ((Zs δ h0 hmono 3).toBase m W.2.1, ((Zs δ h0 hmono 3).toBase m W.2.2.1,
        (Zs δ h0 hmono 3).toBase m W.2.2.2))) := by
  change (((p1ndtW1 δ h0 hmono).prod (p1ndtW1 δ h0 hmono)).toBase m W) = _
  rw [ScBanach.prod_toBase]
  change (((Zs δ h0 hmono 3).prod ((Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3))).toBase m W.1,
    ((Zs δ h0 hmono 3).prod ((Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3))).toBase m W.2) = _
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase]

lemma p1ndt_toBase_Rt (m : ℕ) (W : (p1ndtW2 δ h0 hmono) m) :
    (fun i => (Zs δ h0 hmono 3).toBase m (p1ndtRt hβ δ h0 hmono m W i)) =
      p1ndtRt hβ δ h0 hmono 0 ((p1ndtW2 δ h0 hmono).toBase m W) := by
  funext i
  rw [p1ndtW2_toBase]
  fin_cases i
  · exact p1ndt_toBase_test p1ndt_isTest_chi m
  · exact p1ndt_toBase_test (p1ndt_isTest_b hβ) m
  · rfl
  · rfl
  · exact map_zero _
  · exact map_zero _
  · rfl
  · rfl
  · rfl
  · rfl

theorem p1ndt_toBase_MLvl (m : ℕ) (q : (p1ndtMD δ h0 hmono) m) :
    (p1ndtZ2 δ h0 hmono).toBase m (p1ndtMLvl hG hβ δ h0 hmono m q) =
      p1ndtMLvl hG hβ δ h0 hmono 0 ((p1ndtMD δ h0 hmono).toBase m q) := by
  have hq : (p1ndtMD δ h0 hmono).toBase m q = (q.1, (p1ndtW2 δ h0 hmono).toBase m q.2) := by
    change ((ScBanach.const (Fin 2 → ℝ)).prod (p1ndtW2 δ h0 hmono)).toBase m q = _
    rw [ScBanach.prod_toBase, ScBanach.const_toBase]
  change ((Zs δ h0 hmono 3).prod (Zs δ h0 hmono 3)).toBase m (p1ndtMLvl hG hβ δ h0 hmono m q) = _
  rw [ScBanach.prod_toBase, hq]
  simp only [p1ndtMLvl]
  rw [p1ndt_toBase_shift, p1ndt_toBase_shift, p1ndt_toBase_Rt]

lemma levelMap_p1ndtM (m : ℕ) :
    levelMap (p1ndtM hG hβ δ h0 hmono) m = p1ndtMLvl hG hβ δ h0 hmono m :=
  funext fun q => levelMap_eq_of_toBase_eq (p1ndt_toBase_MLvl hG hβ δ h0 hmono m q)

/-- **The window map is sc-smooth.** -/
theorem p1ndt_isScSmooth_M :
    IsScSmooth (E := p1ndtMD δ h0 hmono) (F := p1ndtZ2 δ h0 hmono) univ
      (p1ndtM hG hβ δ h0 hmono) :=
  IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m q _ => ⟨p1ndtMLvl hG hβ δ h0 hmono m q, p1ndt_toBase_MLvl hG hβ δ h0 hmono m q⟩)
    fun m => by
      rw [levelMap_p1ndtM]
      exact (p1ndt_contDiff_MLvl hG hβ δ h0 hmono m).contDiffOn

end Window

end GWMemoir
