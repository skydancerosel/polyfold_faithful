import GWMemoir.SaQFredJVDPair

/-!
# The correction term at `a = 0`: the pair `(P(η⁺), P(η⁻))` on the two half-cylinders

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map `Â(a, u, η)`
(p. 106), (4.19) (p. 116) and Prop 4.12 (pp. 107, 165–170), for the correction term
`P(G) = ¼ Γ(G)⁻¹ (J^q(G) - J^q(0))(∂_t G + J₀ ∂_s G)` of `GWMemoir.SaQFredJV`.

**The reading.**  For `0 < |a| < 1/2`, `saQJV_P_read` identifies `P_a(v)`, built from the
cut-off gluings, with the coordinate `k` of `P(⊕_a η)` on the two halves of the neck.  At
`a = 0` there is no gluing: the memoir's `Â(0, u, η)` is the pair `(A(u⁺) η⁺, A(u⁻) η⁻)` on the
two half-cylinders of the nodal surface (p. 106).  The extended gluings of
`SaQFredJVCZero.lean` are the neck blocks at `a = 0`, and here we read the resulting pair.

* On the half-cylinder `{s > 1}` at the node `x` the neck block `w_{x,l}(v)` is
  `η(σ_x(s + 1, t)) - η(x)` in the coordinate `l`, and its weak derivatives are the classical
  derivatives of `G⁺ = η ∘ σ_x(· + 1, ·)` (`saQJVE_neckX_read`; the shift `+ 1` is the shift
  `s₀ = 1` of the standard neck charts, the same as in `⊕_a η`).
* The same holds at the node `y` with `G⁻ = η ∘ σ_y(· + 1, ·)` (`saQJVE_neckY_read`).  The map
  `T_0` of the `y` half uses the asymptotic constant at `x`; for a section with matching
  values, `η(x) = η(y)`, so `c_x + w_{y,l}` is the coordinate `l` of `G⁻`.
* Hence, for small blocks, `P_0(v)` on the `x` half is the coordinate `k` of `P(G⁺)` and on the
  `y` half that of `P(G⁻)`, almost everywhere on `{s > 1}` (`saQJVE_P_read_zero`): the pair of
  the two halves at `a = 0` is the correction term of the section on the two half-cylinders.

For `a ≠ 0` the `y` half is read in the `y` coordinates, `G̃(s', t') = ⊕_a η(R - s', ϑ - t')`
(`saQJVE_P_read_gvY`; `saQJV_P_read` states the same with `-P` and the neck coordinates).  For
`s' ≤ R/2 - 1` this is `G⁻(s', t')` (`saQJVE_gvY_eq_GY`), and on the `x` half `⊕_a η = G⁺` for
`s ≤ R/2 - 1` (`saQJVE_gv_eq_GX`); so the readings for `a ≠ 0` and `a = 0` have the same form.

## Main results

* `saQJVE_neckX_read`, `saQJVE_neckY_read`: the neck blocks on level `m` and their weak
  derivatives on `{s > 1}`.
* `saQJVE_gv_eq_GX`, `saQJVE_gvY_eq_GY`: near each end of the neck the glued function is `G^±`.
* **`saQJVE_P_read_zero`**: at `a = 0` the two halves of `P` are `P(G⁺)` and `P(G⁻)`.
* **`saQJVE_P_read_disk`**: for the level maps of the sc-smooth maps `(a, v) ↦ P_a(v)` of
  `saQJVCZ_prop412_LP_disk`, for every `|a| < 1/2`: at `a = 0` the pair `(P(G⁺), P(G⁻))` on
  `{s > 1}`, and for `a ≠ 0` the pair `(P(⊕_a η), P(G̃))` on `(1, R(a)/2 + 1) × S¹`.
* `saQJVE_read_witness`: a nonzero section meeting all hypotheses, on every level.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (glLength glTwist)

noncomputable section

namespace GWMemoir

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-! ## 1. The two half-cylinder functions -/

section Fun

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `G⁺(s, t) = η(σ_x(s + 1, t))`, the section on the half-cylinder at the node `x`. -/
def saQJVE_GX (η : twoSpheres.S → E) : ℝ × ℝ → E := fun x => η (PX (x.1 + 1, x.2))

/-- `G⁻(s, t) = η(σ_y(s + 1, t))`, the section on the half-cylinder at the node `y`. -/
def saQJVE_GY (η : twoSpheres.S → E) : ℝ × ℝ → E := fun x => η (PY (x.1 + 1, x.2))

lemma saQJVE_GX_periodic (η : twoSpheres.S → E) (s t : ℝ) :
    saQJVE_GX η (s, t + 1) = saQJVE_GX η (s, t) := by
  have e : PX (s + 1, t + 1) = PX (s + 1, t) := by
    rw [polar_nodeChart_inl, polar_nodeChart_inl]
    have := expPolar_add_int (s + 1) t 1
    push_cast at this
    rw [this]
  simp only [saQJVE_GX, e]

lemma saQJVE_GY_periodic (η : twoSpheres.S → E) (s t : ℝ) :
    saQJVE_GY η (s, t + 1) = saQJVE_GY η (s, t) := by
  have e : PY (s + 1, t + 1) = PY (s + 1, t) := by
    rw [polar_nodeChart_inr, polar_nodeChart_inr]
    have := expPolar_add_int (s + 1) t 1
    push_cast at this
    rw [this]
  simp only [saQJVE_GY, e]

lemma saQJVE_GX_contDiffOn {η : twoSpheres.S → E}
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1}) :
    ContDiffOn ℝ ∞ (saQJVE_GX η) {x | 0 < x.1} :=
  hX.comp (f := fun x : ℝ × ℝ => (x.1 + 1, x.2))
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn fun x hx => by
      change 1 < x.1 + 1
      have : 0 < x.1 := hx
      linarith

lemma saQJVE_GY_contDiffOn {η : twoSpheres.S → E}
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) :
    ContDiffOn ℝ ∞ (saQJVE_GY η) {x | 0 < x.1} :=
  hY.comp (f := fun x : ℝ × ℝ => (x.1 + 1, x.2))
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn fun x hx => by
      change 1 < x.1 + 1
      have : 0 < x.1 := hx
      linarith

/-- **Near the end at `x` the glued function is `G⁺`**: `⊕_a η = G⁺` for `s ≤ R/2 - 1`. -/
lemma saQJVE_gv_eq_GX {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (η : twoSpheres.S → E)
    {x : ℝ × ℝ} (hx : x.1 ≤ R / 2 - 1) : saQW_gv β R ϑ η x = saQJVE_GX η x := by
  simp only [saQW_gv, saQJVE_GX, βa_one hβ hx, one_smul, sub_self, zero_smul, add_zero]

/-- **Near the end at `y` the glued function is `G⁻`**: in the `y` coordinates,
`G̃(s', t') = ⊕_a η(R - s', ϑ - t') = G⁻(s', t')` for `s' ≤ R/2 - 1`. -/
lemma saQJVE_gvY_eq_GY {β : ℝ → ℝ} (hβ : IsCutoff β) (R ϑ : ℝ) (η : twoSpheres.S → E)
    {x : ℝ × ℝ} (hx : x.1 ≤ R / 2 - 1) : saQJV_gvY β R ϑ η x = saQJVE_GY η x := by
  have hs : R / 2 + 1 ≤ ((R, ϑ) - x : ℝ × ℝ).1 := by
    simp only [Prod.fst_sub]; linarith
  have e : (-(((R, ϑ) - x : ℝ × ℝ).1 - R) + 1, -(((R, ϑ) - x : ℝ × ℝ).2 - ϑ)) =
      (x.1 + 1, x.2) := by
    ext <;> simp
  simp only [saQJV_gvY, saQW_gv, βa_zero hβ hs, zero_smul, zero_add, sub_zero, one_smul, e,
    saQJVE_GY]

end Fun

/-! ## 2. The neck blocks on `{s > 1}` -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- If `w ∈ H^{3+m,δ_m}` is `β⁺(s) (e_l*(G) - c)` almost everywhere, with `G` smooth on
`{s > 0}` and `1`-periodic in `t`, then on `{s > 1}` it is `e_l*(G) - c` and its weak
derivatives are the classical derivatives of `e_l*(G)`. -/
theorem saQJVE_read_of_rep (m : ℕ) (w : H (3 + m) (δ_nonneg δ h0 hmono m)) {G : ℝ × ℝ → E}
    {c : ℝ} (hG : ContDiffOn ℝ ∞ G {x | 0 < x.1}) (hper : ∀ s t, G (s, t + 1) = G (s, t))
    (l : Fin (Module.finrank ℝ E))
    (hw : (valCLM (3 + m) (δ_nonneg δ h0 hmono m) w : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => Real.smoothTransition x.1 * (crd l (G x) - c)) :
    ∀ᵐ x ∂cyl, 1 < x.1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) w x = crd l (G x) - c ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x =
        crd l (fderiv ℝ G x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x =
        crd l (fderiv ℝ G x (1, 0)) := by
  set L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (crd l)
  set F : ℝ × ℝ → ℝ := fun x => L (G x) - c with hF
  have hFc : ∀ b : ℝ, ContDiffOn ℝ ∞ F {x | x.1 ∈ Ioo 1 b} := fun b =>
    (L.contDiff.comp_contDiffOn (hG.mono fun x hx => by
      have h1 : 1 < x.1 := hx.1
      change 0 < x.1
      linarith)).sub contDiffOn_const
  have hperF : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by simp only [hF, hper]
  have hae : ∀ b : ℝ, ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 b →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) w x = F x := fun b => by
    filter_upwards [hw] with x hx hxI
    rw [hx, Real.smoothTransition.one_of_one_le hxI.1.le, one_mul]
    rfl
  have hloc : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 ((n : ℝ) + 2) →
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x = Ds F x ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x = Dt F x := fun n => by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    exact saQW_weak_local (hasWeakDeriv_dHL_s δ h0 hmono m w)
      (hasWeakDeriv_dHL_t δ h0 hmono m w) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) hn (hFc _)
      hperF (hae _)
  filter_upwards [hw, ae_all_iff.2 hloc] with x hx hl hx1
  obtain ⟨n, hn⟩ := exists_nat_gt x.1
  obtain ⟨e1, e2⟩ := hl n ⟨hx1, by linarith⟩
  have hd : DifferentiableAt ℝ G x :=
    (hG.contDiffAt ((isOpen_Ioi.preimage continuous_fst).mem_nhds
      (show x.1 ∈ Ioi (0 : ℝ) by change (0 : ℝ) < x.1; linarith))).differentiableAt (by simp)
  have hDF : fderiv ℝ F x = L.comp (fderiv ℝ G x) :=
    ((L.hasFDerivAt.comp x hd.hasFDerivAt).sub_const _).fderiv
  refine ⟨?_, e2.trans ?_, e1.trans ?_⟩
  · rw [hx, Real.smoothTransition.one_of_one_le hx1.le, one_mul]
  · simp only [Dt, hDF]; rfl
  · simp only [Ds, hDF]; rfl

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {η : Section E twoSpheres}

/-- The neck block `w_{j,l}(v)` on level `m` has the `L²` class of `β⁺(s) (e_l*(η(σ_j(s + s₀, t)))
- e_l*(η(x_j)))`, `v` representing `η` on level `0`. -/
lemma saQJVE_val_neckWL (m : ℕ) {v : (blocks A δ h0 hmono) m}
    (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v)) (j : Fin A.nn)
    (l : Fin (Module.finrank ℝ E)) :
    (valCLM (3 + m) (δ_nonneg δ h0 hmono m) (neckWL δ h0 hmono m (j, l) v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => Real.smoothTransition x.1 *
        (crd l (η (twoSpheres.polar (A.hol j) (x.1 + A.s0 j, x.2))) - crd l (η (A.node j))) := by
  have h := (hrep.2 j l).2.trans (Eventually.of_forall fun x => neckRep_const _ l η x)
  have e0 : (valCLM (3 + m) (δ_nonneg δ h0 hmono m) (neckWL δ h0 hmono m (j, l) v) :
      ℝ × ℝ → ℝ) =
      (H.val (neckBlock ((blocks A δ h0 hmono).toBase m v) j l).2 : ℝ × ℝ → ℝ) := by
    rw [neckBlock, val_neck_toBase]
    rfl
  rw [e0]
  exact h

/-- **The neck block at `x` on `{s > 1}`**: for the standard neck charts with `s₀ = 1` and
level-`m` blocks `v` representing `η` on level `0`, a.e. on `{s > 1}` the neck block `w_{x,l}(v)`
is `e_l*(G⁺) - e_l*(η(x))`, and its weak derivatives `∂_t`, `∂_s` are the classical
derivatives of `e_l*(G⁺)`, `G⁺ = η ∘ σ_x(· + 1, ·)`. -/
theorem saQJVE_neckX_read (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1}) (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, 1 < x.1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) (neckWL δ h0 hmono m (glNodeX A, l) v) x =
        crd l (saQJVE_GX η x) - crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m)
          (dHL δ h0 hmono m 1 (neckWL δ h0 hmono m (glNodeX A, l) v)) x =
        crd l (fderiv ℝ (saQJVE_GX η) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m)
          (dHL δ h0 hmono m 0 (neckWL δ h0 hmono m (glNodeX A, l) v)) x =
        crd l (fderiv ℝ (saQJVE_GX η) x (1, 0)) := by
  refine saQJVE_read_of_rep m _ (saQJVE_GX_contDiffOn hX) (saQJVE_GX_periodic η) l ?_
  have hXn : A.node (glNodeX A) = Sum.inl (pt 2) := saU_node_x
  have hhol : A.hol (glNodeX A) = nodeChart (Sum.inl (pt 2)) := by rw [hA, hXn]
  filter_upwards [saQJVE_val_neckWL m hrep (glNodeX A) l] with x ex
  rw [ex, hhol, h1, hXn]
  rfl

/-- **The neck block at `y` on `{s > 1}`**: as `saQJVE_neckX_read`, with
`G⁻ = η ∘ σ_y(· + 1, ·)`; for a section with matching values the constant `η(y)` is `η(x)`. -/
theorem saQJVE_neckY_read (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hm : IsMatchingSection twoSpheres η)
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl, 1 < x.1 →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) (neckWL δ h0 hmono m (glNodeY A, l) v) x =
        crd l (saQJVE_GY η x) - crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m)
          (dHL δ h0 hmono m 1 (neckWL δ h0 hmono m (glNodeY A, l) v)) x =
        crd l (fderiv ℝ (saQJVE_GY η) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m)
          (dHL δ h0 hmono m 0 (neckWL δ h0 hmono m (glNodeY A, l) v)) x =
        crd l (fderiv ℝ (saQJVE_GY η) x (1, 0)) := by
  refine saQJVE_read_of_rep m _ (saQJVE_GY_contDiffOn hY) (saQJVE_GY_periodic η) l ?_
  have hYn : A.node (glNodeY A) = Sum.inr (pt 2) := saU_node_y
  have hhol : A.hol (glNodeY A) = nodeChart (Sum.inr (pt 2)) := by rw [hA, hYn]
  have hxy : η nodeU_x = η (A.node (glNodeY A)) := by rw [hYn]; exact saU_match hm
  filter_upwards [saQJVE_val_neckWL m hrep (glNodeY A) l] with x ex
  rw [ex, hxy, hhol, h1]
  rfl

end Neck

/-! ## 3. The correction term at `a = 0` -/

section ReadZero

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- The radius `r_q / (K + 1)` below which the readings hold: then `‖η‖ < r_q` everywhere. -/
def saQJVE_r : ℝ := saQExtRad J q / (saQK E + 1)

lemma saQJVE_r_pos : 0 < saQJVE_r J q := by
  have := saQExtRad_pos J q
  have := saQK_nonneg (E := E)
  unfold saQJVE_r
  positivity

/-- **The correction term at `a = 0` on the two half-cylinders**: for every section atlas with
the standard neck charts, every continuous section `η` with matching values, smooth near the
nodes and represented by level-`m` blocks `v` with `‖v‖ < r`, `P_0(v)` built with the neck
blocks at `x` is, a.e. on `{s > 1}`, the coordinate `k` of `P(G⁺)`, and `P_0(v)` built with
the neck blocks at `y` is the coordinate `k` of `P(G⁻)`, `G^± = η ∘ σ_{x,y}(· + 1, ·)`. -/
theorem saQJVE_P_read_zero : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
      (∀ᵐ x ∂cyl, 1 < x.1 →
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJVE_GX η) x)) ∧
      (∀ᵐ x ∂cyl, 1 < x.1 →
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJVE_GY η) x)) := by
  intro A η v hA h1 hc hrep hm hX hY hv
  set K := saQK E
  have hK : 0 ≤ K := saQK_nonneg
  set ρE := saQExtRad J q
  have hρE := saQExtRad_pos J q
  have hv' : ‖v‖ * (K + 1) < ρE := (lt_div_iff₀ (by linarith)).1 hv
  have hKv : K * ‖v‖ < ρE := by nlinarith [norm_nonneg v]
  have hη : ∀ y, ‖η y‖ ≤ K * ‖v‖ := fun y => (saQ_sup_bound hc hrep y).trans
    (mul_le_mul_of_nonneg_left (saQJV_norm_blocks_toBase m v) hK)
  have hcv := saQJV_neckCL_eq δ h0 hmono m hrep
  refine ⟨?_, ?_⟩
  · filter_upwards [saQJV_val_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l))
        v (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v),
      ae_all_iff.2 fun l => saQJVE_neckX_read m hA h1 hrep hX l] with x e1 e2 hx
    change H.val (saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v
      (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k
      ((hη (PX (x.1 + 1, x.2))).trans_lt hKv : ‖saQJVE_GX η x‖ < ρE) ?_
      (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (neckWL δ h0 hmono m (glNodeX A, l) v) x = _
    rw [(e2 l hx).1]; ring
  · filter_upwards [saQJV_val_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
        v (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v),
      ae_all_iff.2 fun l => saQJVE_neckY_read m hA h1 hrep hm hY l] with x e1 e2 hx
    change H.val (saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v
      (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k
      ((hη (PY (x.1 + 1, x.2))).trans_lt hKv : ‖saQJVE_GY η x‖ < ρE) ?_
      (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (neckWL δ h0 hmono m (glNodeY A, l) v) x = _
    rw [(e2 l hx).1]; ring

/-! ## 4. For `a ≠ 0`, with the same radius, and the `y` half in the `y` coordinates -/

/-- **`P_a(v)` for `R ≥ 4`, both halves, in the coordinates of each half**: with the radius of
`saQJVE_P_read_zero`, `P_a(v)` built with the `x` cut-off gluing is, a.e. on
`(1, R/2 + 1) × S¹`, the coordinate `k` of `P(⊕_a η)`, and `P_a(v)` built with the `y` cut-off
gluing is the coordinate `k` of `P(G̃)`, `G̃(s', t') = ⊕_a η(R - s', ϑ - t')` (`saQJV_gvY`). -/
theorem saQJVE_P_read_gvY : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ {R : ℝ} (ϑ : ℝ), 4 ≤ R →
      (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQW_gv stdCutoff R ϑ η) x)) ∧
      (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (R / 2 + 1) →
        H.val (saQJV_P J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJV_gvY stdCutoff R ϑ η) x)) := by
  intro A η v hA h1 hc hrep hm hX hY hv R ϑ hR
  set K := saQK E
  have hK : 0 ≤ K := saQK_nonneg
  set ρE := saQExtRad J q
  have hρE := saQExtRad_pos J q
  have hv' : ‖v‖ * (K + 1) < ρE := (lt_div_iff₀ (by linarith)).1 hv
  have hKv : K * ‖v‖ < ρE := by nlinarith [norm_nonneg v]
  have hη : ∀ y, ‖η y‖ ≤ K * ‖v‖ := fun y => (saQ_sup_bound hc hrep y).trans
    (mul_le_mul_of_nonneg_left (saQJV_norm_blocks_toBase m v) hK)
  have hcv := saQJV_neckCL_eq δ h0 hmono m hrep
  refine ⟨?_, ?_⟩
  · filter_upwards [saQJV_val_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v
        (saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ) v),
      ae_all_iff.2 fun l => saQJV_glCutG_read_level m hA h1 hrep hm hX hY hR ϑ l]
      with x e1 e2 hx
    change H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutX δ h0 hmono m A R ϑ) v
      (saQJV_D δ h0 hmono m (saQJV_cutX δ h0 hmono m A R ϑ) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k ((saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη x).trans_lt hKv)
      ?_ (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (glCutG δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x = _
    rw [(e2 l hx).1]; ring
  · filter_upwards [saQJV_val_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v
        (saQJV_D δ h0 hmono m (saQJV_cutY δ h0 hmono m A R ϑ) v),
      ae_all_iff.2 fun l => saQJV_glCutY_read_level m hA h1 hrep hm hX hY hR ϑ l]
      with x e1 e2 hx
    change H.val (saQJV_L J q δ h0 hmono m k (saQJV_cutY δ h0 hmono m A R ϑ) v
      (saQJV_D δ h0 hmono m (saQJV_cutY δ h0 hmono m A R ϑ) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq (G := saQJV_gvY stdCutoff R ϑ η) J q k
      ((saQJV_gv_norm_le isCutoff_stdCutoff R ϑ hη _).trans_lt hKv)
      ?_ (fun l => (e2 l hx).2.1) (fun l => (e2 l hx).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (glCutY δ h0 hmono isCutoff_stdCutoff R ϑ (glNodeX A) (glNodeY A) m l v) x = _
    rw [(e2 l hx).1]; ring

/-! ## 5. The pair on the disk, for the sc-smooth maps -/

/-- **The two halves of `P` on the disk `{|a| < 1/2}`, `a = 0` included**: for every section
atlas with the standard neck charts, every continuous section `η` with matching values, smooth
near the nodes and represented by level-`m` blocks `v` with `‖v‖ < r`, the level-`m` maps of
the sc-smooth maps `(a, v) ↦ P_a(v)` of `saQJVCZ_prop412_LP_disk` (`x` and `y` half) are:
* at `a = 0`, a.e. on `{s > 1}`, the coordinate `k` of the pair `(P(G⁺), P(G⁻))`, the
  correction term of the section on the two half-cylinders of the nodal surface;
* for `0 < |a| < 1/2`, a.e. on `(1, R(a)/2 + 1) × S¹`, the coordinate `k` of
  `(P(⊕_a η), P(G̃))`, the correction term of the glued section on the two halves of the neck,
  the `y` half in the `y` coordinates. -/
theorem saQJVE_P_read_disk : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
    ∀ a : ℂ, ‖a‖ < 1 / 2 →
      (a = 0 →
        (∀ᵐ x ∂cyl, 1 < x.1 →
          H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
            ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJVE_GX η) x)) ∧
        (∀ᵐ x ∂cyl, 1 < x.1 →
          H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
            ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJVE_GY η) x))) ∧
      (a ≠ 0 →
        (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (glLength a / 2 + 1) →
          H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
            ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q)
              (saQW_gv stdCutoff (glLength a) (glTwist a) η) x)) ∧
        (∀ᵐ x ∂cyl, x.1 ∈ Ioo 1 (glLength a / 2 + 1) →
          H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
            ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
            crd k (saQJV_corr (qJMat J q q) (saQJq J q)
              (saQJV_gvY stdCutoff (glLength a) (glTwist a) η) x))) := by
  intro A η v hA h1 hc hrep hm hX hY hv a ha
  obtain ⟨-, -, ⟨-, -, hPXl⟩, ⟨-, -, hPYl⟩⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  have eX : levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
      ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m) =
      saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) v := hPXl m _
  have eY : levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
      ((a, v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m) =
      saQJV_P J q δ h0 hmono m k (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) v := hPYl m _
  rw [eX, eY]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    have hX0 : (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) =
        fun l => neckWL δ h0 hmono m (glNodeX A, l) :=
      funext fun l => saQJVD_cutXF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l
    have hY0 : (fun l => saQJVCZ_cutYF δ h0 hmono A 0 l m) =
        fun l => neckWL δ h0 hmono m (glNodeY A, l) :=
      funext fun l => saQJVD_cutYF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l
    rw [hX0, hY0]
    exact saQJVE_P_read_zero J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv
  · have hmem : a ∈ omgA := ⟨h, ha⟩
    have hR : 4 ≤ glLength a := (four_lt_glLength h ha).le
    have hXa : (fun l => saQJVCZ_cutXF δ h0 hmono A a l m) =
        saQJV_cutX δ h0 hmono m A (glLength a) (glTwist a) :=
      funext fun l => saQJVD_cutXF_lvl_of_mem δ h0 hmono m A hmem l
    have hYa : (fun l => saQJVCZ_cutYF δ h0 hmono A a l m) =
        saQJV_cutY δ h0 hmono m A (glLength a) (glTwist a) :=
      funext fun l => saQJVD_cutYF_lvl_of_mem δ h0 hmono m A hmem l
    rw [hXa, hYa]
    exact saQJVE_P_read_gvY J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv (glTwist a) hR

end ReadZero

/-! ## 6. The hypotheses are met by a nonzero section on every level -/

section Witness

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace NcJR2 Q] [IsManifold 𝓘(ℝ, NcJR2) ∞ Q]

/-- **Witness**: for every almost complex structure `J` on a manifold modelled on `ℝ²`, every
point `q`, level `m` and coordinate `k`, there are a section atlas with the standard neck charts,
a nonzero continuous section `η` with matching values, smooth near the nodes, and level-`m`
blocks `v` representing it with `‖v‖` below the radius of `saQJVE_P_read_disk`; so for every
`|a| < 1/2`, `a = 0` included, the two halves of `P_a(v)` read as stated there. -/
theorem saQJVE_read_witness (J : AlmostComplexStructure NcJR2 Q) (q : Q) (m : ℕ) :
    ∃ (A : SectionAtlas (E := NcJR2) twoSpheres (fun _ => (0 : NcJR2)))
      (v : (blocks A nodeWeights saQX_wd saQX_wm) m) (η : Section NcJR2 twoSpheres),
      IsStdNeck A ∧ (∀ j, A.s0 j = 1) ∧ IsContSection (fun _ => (0 : NcJR2)) η ∧
      IsRep η ((blocks A nodeWeights saQX_wd saQX_wm).toBase m v) ∧
      IsMatchingSection twoSpheres η ∧ ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} ∧
      ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} ∧ η ≠ 0 ∧ ‖v‖ < saQJVE_r J q :=
  saQJV_halves_witness_level m (saQJVE_r_pos J q)

end Witness

end GWMemoir
