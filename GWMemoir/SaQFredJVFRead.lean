import GWMemoir.SaQFredJVERead

/-!
# The correction term at `a = 0` on the whole cylinder, the end strip `(0, 1] × S¹` included

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the map `Â(a, u, η)`
(p. 106), (4.19) (p. 116) and Prop 4.12 (pp. 107, 165–170), for the correction term
`P(G) = ¼ Γ(G)⁻¹ (J^q(G) - J^q(0))(∂_t G + J₀ ∂_s G)` of `GWMemoir.SaQFredJV`.

`SaQFredJVERead.lean` reads `P_0(v)`, built from the neck blocks, as the pair `(P(G⁺), P(G⁻))`
on `{s > 1}`, `G^± = η ∘ σ_{x,y}(· + 1, ·)`.  On the end strip the neck block carries the factor
`β⁺(s)` (`Real.smoothTransition`), which is `1` for `s ≥ 1` and `0` for `s ≤ 0`.  Here the
reading is extended to the whole cylinder:

* `Ĝ = c + β⁺(s) (G - c)` (`saQJVF_cutG`) is the cut-off of a half-cylinder function `G` at its
  asymptotic value `c`; it is `G` for `s ≥ 1` and the constant `c` for `s ≤ 0`.
* The neck block `w_{x,l}(v)` is the coordinate `l` of `Ĝ⁺ - η(x)` on the whole cylinder, and its
  weak derivatives are the classical derivatives of `Ĝ⁺` a.e., `Ĝ⁺ = saQJVF_cutG G⁺ η(x)`
  (`saQJVF_neckX_read_all`); the same at `y` with `Ĝ⁻` (`saQJVF_neckY_read_all`).  The circle
  `{0} × S¹` is a null set.
* Hence `P_0(v)` on the `x` half is the coordinate `k` of `P(Ĝ⁺)` a.e. on `ℝ × S¹`, and on the `y`
  half that of `P(Ĝ⁻)` (`saQJVF_P_read_zero_all`).  On `{s ≥ 1}` this is `P(G^±)`, on the end
  strip `(0, 1] × S¹` it is `P` of the cut-off function, and on `{s < 0}` it is `0`
  (`saQJVF_corr_cutG_of_neg`).

## Main results

* **`saQJVF_P_read_zero_all`**: at `a = 0`, a.e. on `ℝ × S¹`, the two halves of `P_0(v)` are the
  coordinate `k` of `(P(Ĝ⁺), P(Ĝ⁻))`.
* **`saQJVF_P_read_strip`**: the same on the end strip `(0, 1] × S¹` and on `{s < 0}`, written out.
* **`saQJVF_P_read_disk_zero`**: the same for the level maps at `a = 0` of the sc-smooth maps
  `(a, v) ↦ P_a(v)` of `saQJVCZ_prop412_LP_disk`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "PX" => twoSpheres.polar (nodeChart (Sum.inl (pt 2)))
local notation "PY" => twoSpheres.polar (nodeChart (Sum.inr (pt 2)))

/-! ## 1. The cut-off of a half-cylinder function at its asymptotic value -/

section CutG

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Ĝ(s, t) = c + β⁺(s) (G(s, t) - c)`, `β⁺ = Real.smoothTransition`. -/
def saQJVF_cutG (G : ℝ × ℝ → E) (c : E) : ℝ × ℝ → E :=
  fun x => c + Real.smoothTransition x.1 • (G x - c)

variable {G : ℝ × ℝ → E} {c : E}

lemma saQJVF_cutG_of_one_le {x : ℝ × ℝ} (hx : 1 ≤ x.1) : saQJVF_cutG G c x = G x := by
  simp [saQJVF_cutG, Real.smoothTransition.one_of_one_le hx]

lemma saQJVF_cutG_of_nonpos {x : ℝ × ℝ} (hx : x.1 ≤ 0) : saQJVF_cutG G c x = c := by
  simp [saQJVF_cutG, Real.smoothTransition.zero_of_nonpos hx]

lemma saQJVF_cutG_periodic (hper : ∀ s t, G (s, t + 1) = G (s, t)) (s t : ℝ) :
    saQJVF_cutG G c (s, t + 1) = saQJVF_cutG G c (s, t) := by
  simp only [saQJVF_cutG, hper]

lemma saQJVF_cutG_contDiffOn_pos (hG : ContDiffOn ℝ ∞ G {x | 0 < x.1}) :
    ContDiffOn ℝ ∞ (saQJVF_cutG G c) {x | 0 < x.1} :=
  contDiffOn_const.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.smul
      (hG.sub contDiffOn_const))

lemma saQJVF_cutG_contDiffOn_neg : ContDiffOn ℝ ∞ (saQJVF_cutG G c) {x | x.1 < 0} :=
  contDiffOn_const.congr fun _ hx => saQJVF_cutG_of_nonpos (le_of_lt hx)

/-- The coordinates of `Ĝ - c` are `β⁺(s)` times those of `G - c`. -/
lemma saQJVF_crd_cutG (l : Fin (Module.finrank ℝ E)) (x : ℝ × ℝ) :
    crd l (saQJVF_cutG G c x) - crd l c = Real.smoothTransition x.1 * (crd l (G x) - crd l c) := by
  simp only [saQJVF_cutG, map_add, map_smul, map_sub, smul_eq_mul]
  ring

/-- `‖Ĝ‖` is bounded by every common bound of `‖c‖` and `‖G‖`. -/
lemma saQJVF_norm_cutG_le {C : ℝ} (hc : ‖c‖ ≤ C) (hG : ∀ x, ‖G x‖ ≤ C) (x : ℝ × ℝ) :
    ‖saQJVF_cutG G c x‖ ≤ C := by
  set b := Real.smoothTransition x.1
  have hb0 : 0 ≤ b := Real.smoothTransition.nonneg _
  have hb1 : b ≤ 1 := Real.smoothTransition.le_one _
  have e : saQJVF_cutG G c x = (1 - b) • c + b • G x := by
    simp only [saQJVF_cutG, b, smul_sub, sub_smul, one_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hb0]
  nlinarith [hG x, norm_nonneg c, norm_nonneg (G x)]

/-- **`P(Ĝ) = 0` on `{s < 0}`**, where `Ĝ` is constant. -/
lemma saQJVF_corr_cutG_of_neg (J0 : E →L[ℝ] E) (Jq : E → E →L[ℝ] E) {x : ℝ × ℝ}
    (hx : x.1 < 0) : saQJV_corr J0 Jq (saQJVF_cutG G c) x = 0 := by
  have hev : saQJVF_cutG G c =ᶠ[𝓝 x] fun _ => c := by
    have ho : IsOpen {y : ℝ × ℝ | y.1 < 0} := isOpen_lt continuous_fst continuous_const
    filter_upwards [ho.mem_nhds hx] with y hy
    exact saQJVF_cutG_of_nonpos (le_of_lt hy)
  have hd : fderiv ℝ (saQJVF_cutG G c) x = 0 := by
    rw [hev.fderiv_eq]
    exact fderiv_const_apply c
  simp [saQJV_corr, hd]

end CutG

/-! ## 2. The neck blocks on the whole cylinder -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- If `w ∈ H^{3+m,δ_m}` is `e_l*(G) - c` a.e. on the strip `(a, b) × S¹`, with `G` smooth there
and `1`-periodic in `t`, then the weak derivatives of `w` are the classical derivatives of
`e_l*(G)` a.e. on the strip. -/
theorem saQJVF_read_strip (m : ℕ) (w : H (3 + m) (δ_nonneg δ h0 hmono m)) {G : ℝ × ℝ → E}
    {c a b : ℝ} (hab : a < b) (hG : ContDiffOn ℝ ∞ G {x | x.1 ∈ Ioo a b})
    (hper : ∀ s t, G (s, t + 1) = G (s, t)) (l : Fin (Module.finrank ℝ E))
    (hw : ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) w x = crd l (G x) - c) :
    ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b →
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x =
        crd l (fderiv ℝ G x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x =
        crd l (fderiv ℝ G x (1, 0)) := by
  set L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (crd l)
  set F : ℝ × ℝ → ℝ := fun x => L (G x) - c with hF
  have hFc : ContDiffOn ℝ ∞ F {x | x.1 ∈ Ioo a b} :=
    (L.contDiff.comp_contDiffOn hG).sub contDiffOn_const
  have hperF : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by simp only [hF, hper]
  have hloc := saQW_weak_local (hasWeakDeriv_dHL_s δ h0 hmono m w)
    (hasWeakDeriv_dHL_t δ h0 hmono m w) (Lp.memLp _) (Lp.memLp _) (Lp.memLp _) hab hFc hperF hw
  have hso : IsOpen {x : ℝ × ℝ | x.1 ∈ Ioo a b} := isOpen_Ioo.preimage continuous_fst
  filter_upwards [hloc] with x hl hx
  obtain ⟨e1, e2⟩ := hl hx
  have hd : DifferentiableAt ℝ G x :=
    (hG.contDiffAt (hso.mem_nhds hx)).differentiableAt (by simp)
  have hDF : fderiv ℝ F x = L.comp (fderiv ℝ G x) :=
    ((L.hasFDerivAt.comp x hd.hasFDerivAt).sub_const _).fderiv
  refine ⟨e2.trans ?_, e1.trans ?_⟩
  · simp only [Dt, hDF]; rfl
  · simp only [Ds, hDF]; rfl

/-- If `w ∈ H^{3+m,δ_m}` is `e_l*(Ĝ) - e_l*(c)` a.e., with `G` smooth on `{s > 0}` and
`1`-periodic in `t`, then a.e. on `ℝ × S¹` the weak derivatives of `w` are the classical
derivatives of `e_l*(Ĝ)`, `Ĝ = saQJVF_cutG G c`. -/
theorem saQJVF_read_all (m : ℕ) (w : H (3 + m) (δ_nonneg δ h0 hmono m)) {G : ℝ × ℝ → E}
    {c : E} (hG : ContDiffOn ℝ ∞ G {x | 0 < x.1}) (hper : ∀ s t, G (s, t + 1) = G (s, t))
    (l : Fin (Module.finrank ℝ E))
    (hw : (valCLM (3 + m) (δ_nonneg δ h0 hmono m) w : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => crd l (saQJVF_cutG G c x) - crd l c) :
    ∀ᵐ x ∂cyl,
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) w x = crd l (saQJVF_cutG G c x) - crd l c ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (1, 0)) := by
  have hw' : ∀ a b : ℝ, ∀ᵐ x ∂cyl, x.1 ∈ Ioo a b →
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) w x = crd l (saQJVF_cutG G c x) - crd l c :=
    fun a b => by filter_upwards [hw] with x hx _ using hx
  have hpos : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Ioo 0 ((n : ℝ) + 1) →
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (1, 0)) := fun n =>
    saQJVF_read_strip m w (by positivity)
      ((saQJVF_cutG_contDiffOn_pos hG).mono fun x hx => hx.1)
      (saQJVF_cutG_periodic hper) l (hw' _ _)
  have hneg : ∀ n : ℕ, ∀ᵐ x ∂cyl, x.1 ∈ Ioo (-((n : ℝ) + 1)) 0 →
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 1 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m) (dHL δ h0 hmono m 0 w) x =
        crd l (fderiv ℝ (saQJVF_cutG G c) x (1, 0)) := fun n =>
    saQJVF_read_strip m w (by have := n.cast_nonneg (α := ℝ); linarith)
      (saQJVF_cutG_contDiffOn_neg.mono fun x hx => hx.2)
      (saQJVF_cutG_periodic hper) l (hw' _ _)
  filter_upwards [hw, ae_all_iff.2 hpos, ae_all_iff.2 hneg, ae_fst_ne 0] with x e hp hn hx0
  refine ⟨e, ?_⟩
  rcases lt_or_gt_of_ne hx0 with h | h
  · obtain ⟨n, hn'⟩ := exists_nat_gt (-x.1)
    exact hn n ⟨by linarith, h⟩
  · obtain ⟨n, hn'⟩ := exists_nat_gt x.1
    exact hp n ⟨h, by linarith⟩

variable {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))} {η : Section E twoSpheres}

/-- **The neck block at `x` on the whole cylinder**: for the standard neck charts with `s₀ = 1`
and level-`m` blocks `v` representing `η` on level `0`, a.e. on `ℝ × S¹` the neck block
`w_{x,l}(v)` is `e_l*(Ĝ⁺) - e_l*(η(x))` and its weak derivatives `∂_t`, `∂_s` are the classical
derivatives of `e_l*(Ĝ⁺)`, `Ĝ⁺ = saQJVF_cutG G⁺ η(x)`. -/
theorem saQJVF_neckX_read_all (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hX : ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1}) (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl,
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) (neckWL δ h0 hmono m (glNodeX A, l) v) x =
        crd l (saQJVF_cutG (saQJVE_GX η) (η nodeU_x) x) - crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m)
          (dHL δ h0 hmono m 1 (neckWL δ h0 hmono m (glNodeX A, l) v)) x =
        crd l (fderiv ℝ (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m)
          (dHL δ h0 hmono m 0 (neckWL δ h0 hmono m (glNodeX A, l) v)) x =
        crd l (fderiv ℝ (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x (1, 0)) := by
  refine saQJVF_read_all m _ (saQJVE_GX_contDiffOn hX) (saQJVE_GX_periodic η) l ?_
  have hXn : A.node (glNodeX A) = Sum.inl (pt 2) := saU_node_x
  have hhol : A.hol (glNodeX A) = nodeChart (Sum.inl (pt 2)) := by rw [hA, hXn]
  filter_upwards [saQJVE_val_neckWL m hrep (glNodeX A) l] with x ex
  rw [ex, saQJVF_crd_cutG, hhol, h1, hXn]
  rfl

/-- **The neck block at `y` on the whole cylinder**: as `saQJVF_neckX_read_all`, with
`Ĝ⁻ = saQJVF_cutG G⁻ η(x)`; for a section with matching values `η(y) = η(x)`. -/
theorem saQJVF_neckY_read_all (m : ℕ) {v : (blocks A δ h0 hmono) m} (hA : IsStdNeck A)
    (h1 : ∀ j, A.s0 j = 1) (hrep : IsRep η ((blocks A δ h0 hmono).toBase m v))
    (hm : IsMatchingSection twoSpheres η)
    (hY : ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1}) (l : Fin (Module.finrank ℝ E)) :
    ∀ᵐ x ∂cyl,
      valCLM (3 + m) (δ_nonneg δ h0 hmono m) (neckWL δ h0 hmono m (glNodeY A, l) v) x =
        crd l (saQJVF_cutG (saQJVE_GY η) (η nodeU_x) x) - crd l (η nodeU_x) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m)
          (dHL δ h0 hmono m 1 (neckWL δ h0 hmono m (glNodeY A, l) v)) x =
        crd l (fderiv ℝ (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x (0, 1)) ∧
      valCLM (2 + m) (δ_nonneg δ h0 hmono m)
          (dHL δ h0 hmono m 0 (neckWL δ h0 hmono m (glNodeY A, l) v)) x =
        crd l (fderiv ℝ (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x (1, 0)) := by
  refine saQJVF_read_all m _ (saQJVE_GY_contDiffOn hY) (saQJVE_GY_periodic η) l ?_
  have hYn : A.node (glNodeY A) = Sum.inr (pt 2) := saU_node_y
  have hhol : A.hol (glNodeY A) = nodeChart (Sum.inr (pt 2)) := by rw [hA, hYn]
  have hxy : η nodeU_x = η (A.node (glNodeY A)) := by rw [hYn]; exact saU_match hm
  filter_upwards [saQJVE_val_neckWL m hrep (glNodeY A) l] with x ex
  rw [ex, saQJVF_crd_cutG, hxy, hhol, h1]
  rfl

end Neck

/-! ## 3. The correction term at `a = 0` on the whole cylinder -/

section ReadAll

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) (q : Q) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ) (m : ℕ) (k : Fin (Module.finrank ℝ E))

/-- **The correction term at `a = 0` on the whole cylinder**: under the hypotheses of
`saQJVE_P_read_zero`, `P_0(v)` built with the neck blocks at `x` is, a.e. on `ℝ × S¹`, the
coordinate `k` of `P(Ĝ⁺)`, and `P_0(v)` built with the neck blocks at `y` is the coordinate `k`
of `P(Ĝ⁻)`, `Ĝ^± = η(x) + β⁺(s) (G^± - η(x))`. -/
theorem saQJVF_P_read_zero_all : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
      (∀ᵐ x ∂cyl,
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x)) ∧
      (∀ᵐ x ∂cyl,
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x)) := by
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
      ae_all_iff.2 fun l => saQJVF_neckX_read_all m hA h1 hrep hX l] with x e1 e2
    change H.val (saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v
      (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k
      ((saQJVF_norm_cutG_le (hη _) (fun y => hη _) x).trans_lt hKv) ?_
      (fun l => (e2 l).2.1) (fun l => (e2 l).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (neckWL δ h0 hmono m (glNodeX A, l) v) x = _
    rw [(e2 l).1]; ring
  · filter_upwards [saQJV_val_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l))
        v (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v),
      ae_all_iff.2 fun l => saQJVF_neckY_read_all m hA h1 hrep hm hY l] with x e1 e2
    change H.val (saQJV_L J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v
      (saQJV_D δ h0 hmono m (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v)) x = _
    rw [e1]
    refine saQJV_sum_ent_eq J q k
      ((saQJVF_norm_cutG_le (hη _) (fun y => hη _) x).trans_lt hKv) ?_
      (fun l => (e2 l).2.1) (fun l => (e2 l).2.2)
    rw [hcv]
    funext l
    simp only [Pi.add_apply, saQJV_cv_apply]
    change crd l (η nodeU_x) + valCLM (3 + m) (δ_nonneg δ h0 hmono m)
      (neckWL δ h0 hmono m (glNodeY A, l) v) x = _
    rw [(e2 l).1]; ring

/-- **The end strip and the negative end, written out**: under the same hypotheses, a.e.
* on `{s ≥ 1}`, the two halves of `P_0(v)` are the coordinate `k` of `P(G⁺)`, `P(G⁻)`;
* on the end strip `(0, 1] × S¹`, they are the coordinate `k` of `P(Ĝ⁺)`, `P(Ĝ⁻)`,
  `Ĝ^± = η(x) + β⁺(s) (G^± - η(x))`;
* on `{s < 0}`, they vanish. -/
theorem saQJVF_P_read_strip : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
      (∀ᵐ x ∂cyl, 1 < x.1 →
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJVE_GX η) x) ∧
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q) (saQJVE_GY η) x)) ∧
      (∀ᵐ x ∂cyl, x.1 ∈ Ioc 0 1 →
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x) ∧
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x)) ∧
      (∀ᵐ x ∂cyl, x.1 < 0 →
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeX A, l)) v) x =
          0 ∧
        H.val (saQJV_P J q δ h0 hmono m k (fun l => neckWL δ h0 hmono m (glNodeY A, l)) v) x =
          0) := by
  intro A η v hA h1 hc hrep hm hX hY hv
  obtain ⟨hPX, hPY⟩ := saQJVF_P_read_zero_all J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv
  obtain ⟨hZX, hZY⟩ := saQJVE_P_read_zero J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hZX, hZY] with x ex ey hx
    exact ⟨ex hx, ey hx⟩
  · filter_upwards [hPX, hPY] with x ex ey _
    exact ⟨ex, ey⟩
  · filter_upwards [hPX, hPY] with x ex ey hx
    rw [ex, ey, saQJVF_corr_cutG_of_neg _ _ hx, saQJVF_corr_cutG_of_neg _ _ hx, map_zero]
    exact ⟨rfl, rfl⟩

/-- **The same for the sc-smooth maps at `a = 0`**: under the hypotheses of
`saQJVE_P_read_zero`, the level-`m` maps at `a = 0` of the sc-smooth maps `(a, v) ↦ P_a(v)` of
`saQJVCZ_prop412_LP_disk` (`x` and `y` half) are, a.e. on `ℝ × S¹`, the coordinate `k` of
`P(Ĝ⁺)` and `P(Ĝ⁻)`. -/
theorem saQJVF_P_read_disk_zero : ∀ {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
    {η : Section E twoSpheres} {v : (blocks A δ h0 hmono) m}, IsStdNeck A →
    (∀ j, A.s0 j = 1) → IsContSection (fun _ => (0 : E)) η →
    IsRep η ((blocks A δ h0 hmono).toBase m v) →
    IsMatchingSection twoSpheres η → ContDiffOn ℝ ∞ (fun p => η (PX p)) {p | 1 < p.1} →
    ContDiffOn ℝ ∞ (fun p => η (PY p)) {p | 1 < p.1} → ‖v‖ < saQJVE_r J q →
      (∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutXF δ h0 hmono A)) m
          (((0 : ℂ), v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GX η) (η nodeU_x)) x)) ∧
      (∀ᵐ x ∂cyl,
        H.val (levelMap (saQJVCZ_Pmap J q δ h0 hmono k (saQJVCZ_cutYF δ h0 hmono A)) m
          (((0 : ℂ), v) : ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) m)) x =
          crd k (saQJV_corr (qJMat J q q) (saQJq J q)
            (saQJVF_cutG (saQJVE_GY η) (η nodeU_x)) x)) := by
  intro A η v hA h1 hc hrep hm hX hY hv
  obtain ⟨-, -, ⟨-, -, hPXl⟩, ⟨-, -, hPYl⟩⟩ := saQJVCZ_prop412_LP_disk J q δ h0 hmono k A
  have hX0 : (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) =
      fun l => neckWL δ h0 hmono m (glNodeX A, l) :=
    funext fun l => saQJVD_cutXF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l
  have hY0 : (fun l => saQJVCZ_cutYF δ h0 hmono A 0 l m) =
      fun l => neckWL δ h0 hmono m (glNodeY A, l) :=
    funext fun l => saQJVD_cutYF_lvl_of_not δ h0 hmono m A saQJVD_zero_not_mem l
  rw [hPXl, hPYl]
  change (∀ᵐ x ∂cyl, H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutXF δ h0 hmono A 0 l m) v) x = _) ∧
    (∀ᵐ x ∂cyl, H.val (saQJV_P J q δ h0 hmono m k
      (fun l => saQJVCZ_cutYF δ h0 hmono A 0 l m) v) x = _)
  rw [hX0, hY0]
  exact saQJVF_P_read_zero_all J q δ h0 hmono m k hA h1 hc hrep hm hX hY hv

end ReadAll

end GWMemoir
