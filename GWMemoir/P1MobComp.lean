import GWMemoir.SobolevCompNCkSc
import GWMemoir.SectionSpaces
import GWMemoir.NcAnyBlock

/-!
# Target composition by a family of maps of `S²` on the neck blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66, the neck
semi-norms `|c|² + ‖β⁺(v⁺ − c)‖²_{3,δ₀}`), Lemmas 3.14–3.17 (the transition maps between charts
whose objects are `M_c ∘ (standard object)`), Prop 4.12 (2), (3) and Thm 5.7 (pp. 107, 164–169,
the composition with smooth functions on `H^{3+m,δ_m}(ℝ × S¹)`).

A chart object of the chart at a ghost bubble is `M_c ∘ exp_{u₀}(η)`; a transition between two
such charts with centres `c`, `c′` composes on the target with `g = M_{c′}⁻¹ M_c`.  Near the node
the centre `u₀` takes values near `e₂` and the local addition `p1NLoc` is affine in the chart `φ`
of `S²` at `e₂` (`p1NLoc_chart`), so that in this chart `exp_{u₀}(η)` reads `U + η̃`, with `U` the
reading of `u₀` and `η̃` the reading of `η`.  Composing with `g` and reading back gives
`G(U + η̃) − U`, `G = φ ∘ g ∘ φ⁻¹`.  On a neck block, `η̃ = c + r` with the asymptotic constant `c`
and the remainder `r`, and `U` vanishes at the node, so the new block is

  `(G(c), G(c + U + r) − G(c) − U)`.

For a parameter `w ∈ ℝᵈ` and a smooth `G : ℝᵈ × ℝ² → ℝ²`, this file shows that
`(w, (c, r), U) ↦ (G_w(c), G_w(c + U + r) − G_w(c) − U)` is **sc-smooth** on
`ℝᵈ × (ℝ ⊕ H^{3+m,δ_m})² × (H^{3+m,δ_m})²` (`p1mc_isScSmooth`), through the shifted composition
`(c, r) ↦ G(c + r) − G(c)` of `GWMemoir.SobolevCompNCk` (`sobCompNCk_shift_contDiff`), the
parameter `w` entering as further constant coordinates.  When `G_0 = id`, the map is the identity
in `((c, r), U)` at `w = 0` (`p1mcNeck_zero`).

* `p1mcGk`: the coordinates of `G` as functions of `d + 2` real variables;
* `p1mcNB`, `p1mcNU`, `p1mcDom`: the neck block `(ℝ ⊕ H^{3+m,δ_m})²`, the background
  `(H^{3+m,δ_m})²` and the domain;
* `p1mcLvl m`: the map on level `m`; **`contDiff_p1mcLvl`**, **`toBase_p1mcLvl`**;
* **`p1mc_isScSmooth`**; `p1mcNeck`; **`p1mcNeck_zero`**; **`p1mc_val`** (the blocks pointwise).

The chart reading `G = φ ∘ g ∘ φ⁻¹` of a smooth family of maps `g` with `g_0 = id`, extended to
all of `ℝᵈ × ℝ²`, and the Möbius maps `M_p` as such a family, are in `GWMemoir.P1MobComp2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. Tuples -/

section Tuple

/-- The number of real coordinates of `ℝ²`. -/
abbrev p1mcN : ℕ := Module.finrank ℝ E2

lemma p1mc_crd_vec (c : Fin p1mcN → ℝ) (k : Fin p1mcN) : crd k (ncAny_vec (E := E2) c) = c k := by
  simp [ncAny_vec, crd, Finsupp.single_apply]

lemma contDiff_finAppend {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {d e : ℕ} {a : X → Fin d → F} {b : X → Fin e → F}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun x => Fin.append (a x) (b x)) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · simp only [Fin.append_left]; exact contDiff_pi.1 ha j
  · simp only [Fin.append_right]; exact contDiff_pi.1 hb l

end Tuple

/-! ## 2. The coordinates of `G` -/

section Coord

variable {d : ℕ} (G : (Fin d → ℝ) × E2 → E2)

/-- **The coordinate `k` of `G`** as a function of the `d + 2` variables `(w, x)`. -/
def p1mcGk (k : Fin p1mcN) (y : Fin (d + p1mcN) → ℝ) : ℝ :=
  crd k (G (fun j => y (Fin.castAdd p1mcN j), ncAny_vec fun l => y (Fin.natAdd d l)))

variable {G}

lemma contDiff_p1mcGk (hG : ContDiff ℝ ∞ G) (k : Fin p1mcN) : ContDiff ℝ ∞ (p1mcGk G k) := by
  refine (crdL k).contDiff.comp (hG.comp ?_)
  refine (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ (Fin.castAdd p1mcN j)).prodMk ?_
  exact contDiff_ncAny_vec.comp (contDiff_pi.2 fun l => contDiff_apply ℝ ℝ (Fin.natAdd d l))

lemma p1mcGk_append (k : Fin p1mcN) (w : Fin d → ℝ) (c : Fin p1mcN → ℝ) :
    p1mcGk G k (Fin.append w c) = crd k (G (w, ncAny_vec c)) := by
  simp only [p1mcGk, Fin.append_left, Fin.append_right]

end Coord

/-! ## 3. The spaces -/

section Spaces

variable (d : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **One neck block** `(ℝ ⊕ H^{3+m,δ_m})²`: the asymptotic constant and the remainder of each
coordinate. -/
abbrev p1mcNB : ScBanach := finPiSc fun _ : Fin p1mcN => Neck.scCylC δ h0 hmono

/-- The background `(H^{3+m,δ_m})²`, the reading of the centre near the node. -/
abbrev p1mcNU : ScBanach := finPiSc fun _ : Fin p1mcN => Neck.scCyl δ h0 hmono

/-- The domain `ℝᵈ × (ℝ ⊕ H^{3+m,δ_m})² × (H^{3+m,δ_m})²`. -/
abbrev p1mcDom : ScBanach :=
  (ScBanach.const (Fin d → ℝ)).prod ((p1mcNB δ h0 hmono).prod (p1mcNU δ h0 hmono))

end Spaces

/-! ## 4. The map on each level -/

section Level

variable {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The constant of the coordinate `l` of a neck block on level `m`. -/
def p1mcC (m : ℕ) (b : (p1mcNB δ h0 hmono) m) (l : Fin p1mcN) : ℝ :=
  (b l : ℝ × H (3 + m) (Neck.δ_nonneg δ h0 hmono m)).1

/-- The remainder of the coordinate `l` of a neck block on level `m`. -/
def p1mcR (m : ℕ) (b : (p1mcNB δ h0 hmono) m) (l : Fin p1mcN) :
    H (3 + m) (Neck.δ_nonneg δ h0 hmono m) :=
  (b l : ℝ × H (3 + m) (Neck.δ_nonneg δ h0 hmono m)).2

/-- The background coordinate `l` on level `m`. -/
def p1mcU (m : ℕ) (U : (p1mcNU δ h0 hmono) m) (l : Fin p1mcN) :
    H (3 + m) (Neck.δ_nonneg δ h0 hmono m) :=
  U l

/-- The constant point `(w, c) ∈ ℝ^{d+2}`. -/
def p1mcPt (m : ℕ) (q : (p1mcDom d δ h0 hmono) m) : Fin (d + p1mcN) → ℝ :=
  Fin.append q.1 (p1mcC δ h0 hmono m q.2.1)

/-- The shift `(0, U + r) ∈ (H^{3+m,δ_m})^{d+2}`. -/
def p1mcSh (m : ℕ) (q : (p1mcDom d δ h0 hmono) m) :
    Fin (d + p1mcN) → H (3 + m) (Neck.δ_nonneg δ h0 hmono m) :=
  Fin.append 0 fun l => p1mcU δ h0 hmono m q.2.2 l + p1mcR δ h0 hmono m q.2.1 l

/-- **The new neck block on level `m`**: `(G_w(c), G_w(c + U + r) − G_w(c) − U)`. -/
def p1mcLvl (m : ℕ) (q : (p1mcDom d δ h0 hmono) m) : (p1mcNB δ h0 hmono) m := fun k =>
  ((p1mcGk G k (p1mcPt δ h0 hmono m q),
    SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
        (contDiff_p1mcGk hG k) (p1mcPt δ h0 hmono m q) (p1mcSh δ h0 hmono m q) -
      p1mcU δ h0 hmono m q.2.2 k) :
    ℝ × H (3 + m) (Neck.δ_nonneg δ h0 hmono m))

/-- **The map** `(w, (c, r), U) ↦ (G_w(c), G_w(c + U + r) − G_w(c) − U)` on level `0`. -/
abbrev p1mcNeck : (p1mcDom d δ h0 hmono) 0 → (p1mcNB δ h0 hmono) 0 := p1mcLvl hG δ h0 hmono 0

/-! ### Smoothness on each level -/

lemma contDiff_p1mcBl (m : ℕ) (l : Fin p1mcN) :
    ContDiff ℝ ∞ fun q : (p1mcDom d δ h0 hmono) m =>
      (q.2.1 l : ℝ × H (3 + m) (Neck.δ_nonneg δ h0 hmono m)) :=
  contDiff_pi.1 (contDiff_fst.comp contDiff_snd) l

lemma contDiff_p1mcC (m : ℕ) (l : Fin p1mcN) :
    ContDiff ℝ ∞ fun q : (p1mcDom d δ h0 hmono) m => p1mcC δ h0 hmono m q.2.1 l :=
  contDiff_fst.comp (contDiff_p1mcBl δ h0 hmono m l)

lemma contDiff_p1mcR (m : ℕ) (l : Fin p1mcN) :
    ContDiff ℝ ∞ fun q : (p1mcDom d δ h0 hmono) m => p1mcR δ h0 hmono m q.2.1 l :=
  contDiff_snd.comp (contDiff_p1mcBl δ h0 hmono m l)

lemma contDiff_p1mcU (m : ℕ) (l : Fin p1mcN) :
    ContDiff ℝ ∞ fun q : (p1mcDom d δ h0 hmono) m => p1mcU δ h0 hmono m q.2.2 l :=
  contDiff_pi.1 (contDiff_snd.comp contDiff_snd) l

lemma contDiff_p1mcPt (m : ℕ) :
    ContDiff ℝ ∞ (p1mcPt (d := d) δ h0 hmono m) :=
  contDiff_finAppend contDiff_fst (contDiff_pi.2 fun l => contDiff_p1mcC δ h0 hmono m l)

lemma contDiff_p1mcSh (m : ℕ) :
    ContDiff ℝ ∞ (p1mcSh (d := d) δ h0 hmono m) :=
  contDiff_finAppend contDiff_const
    (contDiff_pi.2 fun l => (contDiff_p1mcU δ h0 hmono m l).add (contDiff_p1mcR δ h0 hmono m l))

/-- **Every level map is `C^∞`.** -/
theorem contDiff_p1mcLvl (m : ℕ) : ContDiff ℝ ∞ (p1mcLvl hG δ h0 hmono m) := by
  refine contDiff_pi.2 fun k => ?_
  have h1 : ContDiff ℝ ∞ fun q : (p1mcDom d δ h0 hmono) m =>
      SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
        (contDiff_p1mcGk hG k) (p1mcPt δ h0 hmono m q) (p1mcSh δ h0 hmono m q) :=
    ContDiff.comp (g := fun z : (Fin (d + p1mcN) → ℝ) ×
        (Fin (d + p1mcN) → H (3 + m) (Neck.δ_nonneg δ h0 hmono m)) =>
          SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
            (contDiff_p1mcGk hG k) z.1 z.2)
      (f := fun q : (p1mcDom d δ h0 hmono) m => (p1mcPt δ h0 hmono m q, p1mcSh δ h0 hmono m q))
      (SobCompNC1.sobCompNCk_shift_contDiff (n := d + p1mcN) (by omega : 3 ≤ 3 + m)
        (Neck.δ_nonneg δ h0 hmono m) (contDiff_p1mcGk hG k))
      ((contDiff_p1mcPt δ h0 hmono m).prodMk (contDiff_p1mcSh δ h0 hmono m))
  have h : ContDiff ℝ ∞ fun q : (p1mcDom d δ h0 hmono) m =>
      ((p1mcGk G k (p1mcPt δ h0 hmono m q),
        SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
          (contDiff_p1mcGk hG k) (p1mcPt δ h0 hmono m q) (p1mcSh δ h0 hmono m q) -
        p1mcU δ h0 hmono m q.2.2 k) : ℝ × H (3 + m) (Neck.δ_nonneg δ h0 hmono m)) :=
    ((contDiff_p1mcGk hG k).comp (contDiff_p1mcPt δ h0 hmono m)).prodMk
      (h1.sub (contDiff_p1mcU δ h0 hmono m k))
  exact h

/-! ### The inclusions -/

lemma p1mc_val_toBase (m : ℕ) (u : (Neck.scCyl δ h0 hmono) m) :
    H.val ((Neck.scCyl δ h0 hmono).toBase m u) = H.val u :=
  Neck.val_toBase δ h0 hmono m u

lemma p1mcNB_toBase_l (m : ℕ) (b : (p1mcNB δ h0 hmono) m) (l : Fin p1mcN) :
    (p1mcNB δ h0 hmono).toBase m b l = (Neck.scCylC δ h0 hmono).toBase m (b l) :=
  congrFun (finPiScale_toBase (fun _ : Fin p1mcN => (Neck.scCylC δ h0 hmono).toScScale) m b) l

lemma p1mc_scCylC_toBase (m : ℕ) (x : (Neck.scCylC δ h0 hmono) m) :
    ((Neck.scCylC δ h0 hmono).toBase m x : ℝ × H 3 (Neck.δ_nonneg δ h0 hmono 0)) =
      ((x : ℝ × H (3 + m) (Neck.δ_nonneg δ h0 hmono m)).1,
        (Neck.scCyl δ h0 hmono).toBase m (x : ℝ × H (3 + m) (Neck.δ_nonneg δ h0 hmono m)).2) := by
  have h := ScBanach.prod_toBase (ScBanach.const ℝ) (Neck.scCyl δ h0 hmono) m x
  rw [ScBanach.const_toBase] at h
  exact h

lemma p1mcC_toBase (m : ℕ) (b : (p1mcNB δ h0 hmono) m) (l : Fin p1mcN) :
    p1mcC δ h0 hmono 0 ((p1mcNB δ h0 hmono).toBase m b) l = p1mcC δ h0 hmono m b l := by
  change ((p1mcNB δ h0 hmono).toBase m b l : ℝ × H 3 (Neck.δ_nonneg δ h0 hmono 0)).1 = _
  rw [p1mcNB_toBase_l, p1mc_scCylC_toBase]
  rfl

lemma p1mcR_toBase (m : ℕ) (b : (p1mcNB δ h0 hmono) m) (l : Fin p1mcN) :
    p1mcR δ h0 hmono 0 ((p1mcNB δ h0 hmono).toBase m b) l =
      (Neck.scCyl δ h0 hmono).toBase m (p1mcR δ h0 hmono m b l) := by
  change ((p1mcNB δ h0 hmono).toBase m b l : ℝ × H 3 (Neck.δ_nonneg δ h0 hmono 0)).2 = _
  rw [p1mcNB_toBase_l, p1mc_scCylC_toBase]
  rfl

lemma p1mcU_toBase (m : ℕ) (U : (p1mcNU δ h0 hmono) m) (l : Fin p1mcN) :
    p1mcU δ h0 hmono 0 ((p1mcNU δ h0 hmono).toBase m U) l =
      (Neck.scCyl δ h0 hmono).toBase m (p1mcU δ h0 hmono m U l) :=
  congrFun (finPiScale_toBase (fun _ : Fin p1mcN => (Neck.scCyl δ h0 hmono).toScScale) m U) l

lemma p1mcDom_toBase (m : ℕ) (q : (p1mcDom d δ h0 hmono) m) :
    (p1mcDom d δ h0 hmono).toBase m q =
      (q.1, ((p1mcNB δ h0 hmono).toBase m q.2.1, (p1mcNU δ h0 hmono).toBase m q.2.2)) := by
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]

lemma p1mcPt_toBase (m : ℕ) (q : (p1mcDom d δ h0 hmono) m) :
    p1mcPt δ h0 hmono 0 ((p1mcDom d δ h0 hmono).toBase m q) = p1mcPt δ h0 hmono m q := by
  rw [p1mcDom_toBase]
  simp only [p1mcPt]
  congr 1
  funext l
  exact p1mcC_toBase δ h0 hmono m q.2.1 l

lemma p1mcSh_toBase (m : ℕ) (q : (p1mcDom d δ h0 hmono) m) :
    p1mcSh δ h0 hmono 0 ((p1mcDom d δ h0 hmono).toBase m q) =
      fun i => (Neck.scCyl δ h0 hmono).toBase m (p1mcSh δ h0 hmono m q i) := by
  rw [p1mcDom_toBase]
  funext i
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · simp only [p1mcSh, Fin.append_left, Pi.zero_apply]
    exact ((Neck.scCyl δ h0 hmono).toBase m).map_zero.symm
  · simp only [p1mcSh, Fin.append_right]
    rw [p1mcR_toBase, p1mcU_toBase]
    exact (((Neck.scCyl δ h0 hmono).toBase m).map_add _ _).symm

/-- The shifted composition commutes with the inclusions. -/
lemma p1mc_toBase_shift (m : ℕ) {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F)
    (c : Fin n → ℝ) (R : Fin n → H (3 + m) (Neck.δ_nonneg δ h0 hmono m)) :
    (Neck.scCyl δ h0 hmono).toBase m
        (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m) hF c R) =
      SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hF c
        (fun i => (Neck.scCyl δ h0 hmono).toBase m (R i)) := by
  refine SobCompN.sobCompN_eq_compShift (by omega : 3 ≤ 3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hF ?_
  have e1 := Neck.val_toBase δ h0 hmono m
    (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m) hF c R)
  have e2 : ∀ i, H.val ((Neck.scCyl δ h0 hmono).toBase m (R i)) = H.val (R i) := fun i =>
    Neck.val_toBase δ h0 hmono m (R i)
  filter_upwards [SobCompN.sobCompN_val_compShift (by omega : 3 ≤ 3 + m)
    (Neck.δ_nonneg δ h0 hmono m) hF c R] with x hx
  have e3 : (fun i => (H.val ((Neck.scCyl δ h0 hmono).toBase m (R i)) : ℝ × ℝ → ℝ) x) =
      fun i => (H.val (R i) : ℝ × ℝ → ℝ) x := funext fun i => by rw [e2 i]
  erw [e1]
  rw [hx, e3]

/-- **The level maps commute with the inclusions.** -/
theorem toBase_p1mcLvl (m : ℕ) (q : (p1mcDom d δ h0 hmono) m) :
    (p1mcNB δ h0 hmono).toBase m (p1mcLvl hG δ h0 hmono m q) =
      p1mcLvl hG δ h0 hmono 0 ((p1mcDom d δ h0 hmono).toBase m q) := by
  funext k
  rw [p1mcNB_toBase_l, p1mc_scCylC_toBase]
  simp only [p1mcLvl]
  have hs : (Neck.scCyl δ h0 hmono).toBase m
      (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
        (contDiff_p1mcGk hG k) (p1mcPt δ h0 hmono m q) (p1mcSh δ h0 hmono m q) -
        p1mcU δ h0 hmono m q.2.2 k) =
      (Neck.scCyl δ h0 hmono).toBase m
        (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + m) (Neck.δ_nonneg δ h0 hmono m)
          (contDiff_p1mcGk hG k) (p1mcPt δ h0 hmono m q) (p1mcSh δ h0 hmono m q)) -
        (Neck.scCyl δ h0 hmono).toBase m (p1mcU δ h0 hmono m q.2.2 k) :=
    map_sub _ _ _
  rw [hs, p1mcPt_toBase, p1mcSh_toBase, p1mc_toBase_shift]
  congr 2
  rw [p1mcDom_toBase, p1mcU_toBase]

end Level

/-! ## 5. Sc-smoothness -/

section Sc

variable {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma levelMap_p1mcNeck (m : ℕ) :
    levelMap (p1mcNeck hG δ h0 hmono) m = p1mcLvl hG δ h0 hmono m :=
  funext fun q => levelMap_eq_of_toBase_eq (toBase_p1mcLvl hG δ h0 hmono m q)

/-- **Target composition on a neck block is sc-smooth in `(w, (c, r), U)`**: for a smooth
`G : ℝᵈ × ℝ² → ℝ²`, the map `(w, (c, r), U) ↦ (G_w(c), G_w(c + U + r) − G_w(c) − U)` from
`ℝᵈ × (ℝ ⊕ H^{3+m,δ_m})² × (H^{3+m,δ_m})²` to `(ℝ ⊕ H^{3+m,δ_m})²` is sc-smooth (Definition 1.1.15
of the book), by Proposition 1.2.4 in the form `IsScSmooth.of_contDiffOn_levels`. -/
theorem p1mc_isScSmooth :
    IsScSmooth (E := p1mcDom d δ h0 hmono) (F := p1mcNB δ h0 hmono) univ
      (p1mcNeck hG δ h0 hmono) :=
  IsScSmooth.of_contDiffOn_levels (isScDomain_univ _)
    (fun m q _ => ⟨p1mcLvl hG δ h0 hmono m q, toBase_p1mcLvl hG δ h0 hmono m q⟩)
    fun m => by
      rw [levelMap_p1mcNeck]
      exact (contDiff_p1mcLvl hG δ h0 hmono m).contDiffOn

end Sc

/-! ## 6. The blocks pointwise, and the identity at `w = 0` -/

section Pointwise

variable {d : ℕ} {G : (Fin d → ℝ) × E2 → E2} (hG : ContDiff ℝ ∞ G)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma p1mc_val_sub {k : ℕ} {e : ℝ} {he : 0 ≤ e} (a b : H k he) :
    (H.val (a - b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x - H.val b x :=
  Lp.coeFn_sub (H.val a) (H.val b)

lemma p1mc_val_add {k : ℕ} {e : ℝ} {he : 0 ≤ e} (a b : H k he) :
    (H.val (a + b) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => H.val a x + H.val b x :=
  Lp.coeFn_add (H.val a) (H.val b)

/-- The shift tuple pointwise: `0` in the parameter slots and `U + r` in the others. -/
lemma p1mc_val_sh (q : (p1mcDom d δ h0 hmono) 0) :
    ∀ᵐ x ∂cyl, (fun i => H.val (p1mcSh δ h0 hmono 0 q i) x) = Fin.append 0 fun l =>
      H.val (p1mcU δ h0 hmono 0 q.2.2 l) x +
        H.val (p1mcR δ h0 hmono 0 q.2.1 l) x := by
  have h0' : (H.val (0 : H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)) : ℝ × ℝ → ℝ) =ᵐ[cyl] 0 :=
    Lp.coeFn_zero ℝ 2 cyl
  filter_upwards [h0', ae_all_iff.2 fun l => p1mc_val_add
    (p1mcU δ h0 hmono 0 q.2.2 l) (p1mcR δ h0 hmono 0 q.2.1 l)]
    with x hx0 hxa
  funext i
  refine Fin.addCases (fun j => ?_) (fun l => ?_) i
  · simp only [p1mcSh, Fin.append_left, Pi.zero_apply]; exact hx0
  · simp only [p1mcSh, Fin.append_right]; exact hxa l

/-- **The remainder of the new block pointwise**:
`G_w(c + U(x) + r(x)) − G_w(c) − U(x)`, coordinate `k`. -/
theorem p1mc_val (q : (p1mcDom d δ h0 hmono) 0) (k : Fin p1mcN) :
    (H.val ((p1mcNeck hG δ h0 hmono q k : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).2) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      crd k (G (q.1, ncAny_vec fun l => p1mcC δ h0 hmono 0 q.2.1 l +
          (H.val (p1mcU δ h0 hmono 0 q.2.2 l) x +
            H.val (p1mcR δ h0 hmono 0 q.2.1 l) x))) -
        crd k (G (q.1, ncAny_vec (p1mcC δ h0 hmono 0 q.2.1))) -
        H.val (p1mcU δ h0 hmono 0 q.2.2 k) x := by
  filter_upwards [p1mc_val_sub (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + 0)
      (Neck.δ_nonneg δ h0 hmono 0) (contDiff_p1mcGk hG k) (p1mcPt δ h0 hmono 0 q)
      (p1mcSh δ h0 hmono 0 q)) (p1mcU δ h0 hmono 0 q.2.2 k),
    SobCompN.sobCompN_val_compShift (by omega : 3 ≤ 3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (contDiff_p1mcGk hG k) (p1mcPt δ h0 hmono 0 q) (p1mcSh δ h0 hmono 0 q),
    p1mc_val_sh q] with x h1 h2 h3
  change H.val (SobCompN.sobCompN_compShift (by omega : 3 ≤ 3 + 0) (Neck.δ_nonneg δ h0 hmono 0)
      (contDiff_p1mcGk hG k) (p1mcPt δ h0 hmono 0 q) (p1mcSh δ h0 hmono 0 q) -
      p1mcU δ h0 hmono 0 q.2.2 k) x = _
  rw [h1, h2, h3]
  have e : p1mcPt δ h0 hmono 0 q + Fin.append 0 (fun l =>
      H.val (p1mcU δ h0 hmono 0 q.2.2 l) x +
        H.val (p1mcR δ h0 hmono 0 q.2.1 l) x) =
      Fin.append q.1 fun l => p1mcC δ h0 hmono 0 q.2.1 l +
        (H.val (p1mcU δ h0 hmono 0 q.2.2 l) x +
          H.val (p1mcR δ h0 hmono 0 q.2.1 l) x) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun l => ?_) i
    · simp only [p1mcPt, Pi.add_apply, Fin.append_left, Pi.zero_apply, add_zero]
    · simp only [p1mcPt, Pi.add_apply, Fin.append_right]
  rw [e, p1mcPt, p1mcGk_append, p1mcGk_append]

/-- The constant of the new block: `G_w(c)`, coordinate `k`. -/
theorem p1mc_const (q : (p1mcDom d δ h0 hmono) 0) (k : Fin p1mcN) :
    (p1mcNeck hG δ h0 hmono q k : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).1 =
      crd k (G (q.1, ncAny_vec (p1mcC δ h0 hmono 0 q.2.1))) := by
  change p1mcGk G k (p1mcPt δ h0 hmono 0 q) = _
  rw [p1mcPt, p1mcGk_append]

/-- **At a parameter where `G_w = id`, the map is the identity on the neck block**, whatever the
background `U`. -/
theorem p1mcNeck_id (q : (p1mcDom d δ h0 hmono) 0) (hid : ∀ x, G (q.1, x) = x) :
    p1mcNeck hG δ h0 hmono q = q.2.1 := by
  funext k
  refine Prod.ext ?_ ?_
  · rw [p1mc_const, hid, p1mc_crd_vec]; rfl
  · apply valCLM_injective (m := 3 + 0) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine Lp.ext ?_
    change (H.val ((p1mcNeck hG δ h0 hmono q k : ℝ × H (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).2) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] H.val (p1mcR δ h0 hmono 0 q.2.1 k)
    filter_upwards [p1mc_val hG q k] with x hx
    rw [hx, hid, hid, p1mc_crd_vec, p1mc_crd_vec]
    ring

/-- **The identity at `w = 0`** when `G_0 = id`. -/
theorem p1mcNeck_zero (hG0 : ∀ x, G (0, x) = x) (b : (p1mcNB δ h0 hmono) 0)
    (U : (p1mcNU δ h0 hmono) 0) :
    p1mcNeck hG δ h0 hmono ((0 : Fin d → ℝ), (b, U)) = b :=
  p1mcNeck_id hG _ hG0

end Pointwise

/-! ## 7. A witness -/

/-- The translation family `G_w(x) = x + w₀ e₀`, `d = 1`: smooth, the identity at `w = 0`, and
not the identity at `w = 1`. -/
def p1mcTr (q : (Fin 1 → ℝ) × E2) : E2 := q.2 + q.1 0 • EuclideanSpace.single 0 1

lemma contDiff_p1mcTr : ContDiff ℝ ∞ p1mcTr :=
  contDiff_snd.add (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).smul contDiff_const)

lemma p1mcTr_zero (x : E2) : p1mcTr (0, x) = x := by simp [p1mcTr]

lemma p1mcTr_ne (x : E2) : p1mcTr (fun _ => 1, x) ≠ x := by
  intro h
  have h' : (1 : ℝ) • (EuclideanSpace.single 0 1 : E2) = 0 := by
    have := congrArg (fun y => y - x) h
    simp only [p1mcTr, add_sub_cancel_left, sub_self] at this
    exact this
  have := congrFun (congrArg (fun v : E2 => (v : Fin 2 → ℝ)) h') 0
  simp at this

/-- **Witness**: the hypotheses of `p1mc_isScSmooth` and `p1mcNeck_zero` hold for the translation
family. -/
theorem p1mc_witness (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    IsScSmooth (E := p1mcDom 1 δ h0 hmono) (F := p1mcNB δ h0 hmono) univ
        (p1mcNeck contDiff_p1mcTr δ h0 hmono) ∧
      ∀ b U, p1mcNeck contDiff_p1mcTr δ h0 hmono ((0 : Fin 1 → ℝ), (b, U)) = b :=
  ⟨p1mc_isScSmooth contDiff_p1mcTr δ h0 hmono,
    fun b U => p1mcNeck_zero contDiff_p1mcTr p1mcTr_zero b U⟩

end GWMemoir
