import GWMemoir.P1Glob2T3
import GWMemoir.P1CornerM04

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: tools for the closure condition near the nodal strata

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the family `P1GData2` (`GWMemoir.P1Glob2T3`, `P1G2Proper`).

## The closure condition through a closed set

* **`t4g_closedAt_of_closed`**: if the points of `O'` isomorphic to points of `U` lie in a closed
  set `K`, the closure condition `T4gClosedAt Ψ Ψ' U` only has to be checked at the points of `K`.
* `t4g_closedAt_of_isEmpty_on`: no object of `Ψ` at a point of `U` is isomorphic to an object
  of `Ψ'`.

## The smooth chart near a marked point

The objects of the smooth chart are `u_{p, ξ} = M_p ∘ ex_id(ξ)`, `ex(y, v) = (y + v)/|y + v|`
(`v ⊥ y`, read in `ℝ³`).

* `p1prop_normalize_dist`: `x ↦ x/|x|` is `1`-Lipschitz on `{|x| ≥ 1}`;
  **`p1prop_ex_dist`**: `|ex(y, v) − ex(y, v')| ≤ |v − v'|`;
* **`p1prop_sm_near`**: for `(p, ξ)` near `(c₀, ξ₀)` and `y` near the marked point `eᵢ`,
  `u_{p, ξ}(y)` is near `pᵢ = u_{p, ξ}(eᵢ)`, uniformly: the sup bound of the sections
  (`p1_incD_sup_bound`) and the continuity of `ex_id(ξ₀)` at `eᵢ`.

## The Möbius normalization of `S_a` as `a → 0`

The marked points of the sphere model of `S_a` (stratum `s`) are `W(a) = (e₀, e₂, χ⁻¹(κ(a)))` in
the order (main, ghost, ghost), `κ(a) = κ(c(a)) → 0`.  The isomorphism of an object of a
ghost-bubble chart over `a ≠ 0` with an object of the smooth chart is `M_{W(a)}⁻¹`
(`p1nst_iso_iff_ne`).  The image of the image `-e₂` of the stabilization point:

* `p1propScAut l`: the scaling `χ ↦ l χ` as a holomorphic automorphism; it keeps `e₂` and `-e₂`;
* `p1prop_mobInv_aut`: `M_{Φ ∘ p}⁻¹ ∘ Φ = M_p⁻¹` for a holomorphic automorphism `Φ`;
* **`p1prop_mobInv_W`**: `M_{W(a)}⁻¹(-e₂) → e_m` as `a → 0`, `m` the label of the main sphere.
  After the scaling by `κ(a)⁻¹` the triple is `(χ⁻¹(κ(a)⁻¹), e₂, e₀) → (-e₂, e₂, e₀)`, a point of
  `Conf₃(S²)`, and `(p, x) ↦ M_p⁻¹(x)` is continuous there.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The closure condition through a closed set -/

section Closed

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ Φ' : (t4gCat Ob haut).Uniformizer}

/-- **The closure condition through a closed set**: if every point of `O'` isomorphic to a point
of `U` lies in the closed set `K`, it suffices to check the closure condition at the points of
`K`. -/
theorem t4g_closedAt_of_closed {U : Set Φ.O} {K : Set Φ'.O} (hK : IsClosed K)
    (hIm : ∀ p ∈ U, ∀ q, Nonempty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q).1) → q ∈ K)
    (h : ∀ q ∈ K, (∀ p : Φ.O, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q).1)) →
      ∀ᶠ q' in 𝓝 q, ∀ p ∈ U, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q').1)) :
    T4gClosedAt Φ Φ' U := by
  intro q _ hE
  by_cases hq : q ∈ K
  · exact h q hq hE
  · filter_upwards [hK.isOpen_compl.mem_nhds hq] with q' hq' p hp
    exact ⟨fun f => hq' (hIm p hp q' ⟨f⟩)⟩

/-- **No object at a point of `U` is isomorphic to an object of `Ψ'`**: the closure condition
holds on `U`. -/
theorem t4g_closedAt_of_isEmpty_on {U : Set Φ.O}
    (h : ∀ p ∈ U, ∀ q, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q).1)) :
    T4gClosedAt Φ Φ' U :=
  fun _ _ _ => Eventually.of_forall fun q' p hp => h p hp q'

end Closed

/-! ## 2. The local addition of `S²` is `1`-Lipschitz in the fibre -/

section Ex

/-- **`x ↦ x/|x|` is `1`-Lipschitz on `{|x| ≥ 1}`**: with `a = |x|`, `b = |x'|`, `t = ⟨x, x'⟩`,
`|x/a − x'/b|² = 2 − 2t/(ab) ≤ a² + b² − 2t = |x − x'|²`. -/
lemma p1prop_normalize_dist {x x' : E3} (hx : 1 ≤ ‖x‖) (hx' : 1 ≤ ‖x'‖) :
    ‖‖x‖⁻¹ • x - ‖x'‖⁻¹ • x'‖ ≤ ‖x - x'‖ := by
  have ha : 0 < ‖x‖ := by linarith
  have hb : 0 < ‖x'‖ := by linarith
  have hcs : inner ℝ x x' ≤ ‖x‖ * ‖x'‖ := real_inner_le_norm x x'
  have h1 : ‖‖x‖⁻¹ • x - ‖x'‖⁻¹ • x'‖ ^ 2 =
      2 - 2 * (inner ℝ x x' / (‖x‖ * ‖x'‖)) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_norm, abs_norm]
    field_simp
    ring
  have h2 : ‖x - x'‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x x' + ‖x'‖ ^ 2 := norm_sub_sq_real x x'
  set q := inner ℝ x x' / (‖x‖ * ‖x'‖) with hq
  have hab : 0 < ‖x‖ * ‖x'‖ := mul_pos ha hb
  have ht : inner ℝ x x' = q * (‖x‖ * ‖x'‖) := by rw [hq]; field_simp
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hab]; exact hcs
  have hab1 : 1 ≤ ‖x‖ * ‖x'‖ := by nlinarith
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h1, h2, ht]
  rcases le_or_gt 0 q with hq0 | hq0
  · nlinarith [sq_nonneg (‖x‖ - ‖x'‖), mul_nonneg hq0 (sub_nonneg.2 hab1),
      mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hab1)]
  · nlinarith [sq_nonneg (‖x‖ - ‖x'‖), mul_nonneg (neg_nonneg.2 hq0.le) (sub_nonneg.2 hab1)]

lemma p1prop_one_le_norm (y : S2) (w : E2) : 1 ≤ ‖(y : E3) + incD y w‖ := by
  have h : ‖(y : E3) + incD y w‖ ^ 2 = 1 + ‖incD y w‖ ^ 2 := by
    rw [norm_add_sq_real, inner_incD, p1m_norm]; ring
  nlinarith [norm_nonneg ((y : E3) + incD y w), sq_nonneg ‖incD y w‖]

/-- **`|ex(y, v) − ex(y, v')| ≤ |v − v'|`** for the radial local addition of `S²`, the tangent
vectors read in `ℝ³`. -/
theorem p1prop_ex_dist (y : S2) (v v' : E2) :
    dist (ncM_localAddition.ex ⟨y, v⟩) (ncM_localAddition.ex ⟨y, v'⟩) ≤
      ‖incD y v - incD y v'‖ := by
  rw [Subtype.dist_eq, dist_eq_norm, ncM_localAddition_ex_coe, ncM_localAddition_ex_coe]
  refine (p1prop_normalize_dist (p1prop_one_le_norm y v) (p1prop_one_le_norm y v')).trans_eq ?_
  congr 1
  abel

end Ex

/-! ## 3. The smooth chart near a marked point -/

section SmNear

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma p1prop_smEx_eq (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0) :
    p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) = p1MobInv p ∘ p1SmU hA δ h0 hmono p ξ := by
  funext y
  simp only [Function.comp_apply, p1SmU, p1MobInv_p1Mob]

lemma p1prop_smEx_continuous (ξ : (p1H0 hA δ h0 hmono) 0) :
    Continuous (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1)) := by
  rw [p1prop_smEx_eq hA δ h0 hmono p1Std ξ]
  exact (contMDiff_p1MobInv_left p1Std).continuous.comp (p1SmU_continuous hA δ h0 hmono p1Std ξ)

lemma p1prop_smEx_pt (ξ : (p1H0 hA δ h0 hmono) 0) (i : Fin 3) :
    p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) (pt i) = pt i := by
  simp only [p1SmEx, p1sm_sec_pt, p1sm_ex_zero]

/-- `|ex_id(ξ)(y) − ex_id(ξ₀)(y)| ≤ K |ξ − ξ₀|`, `K = p1IncK A` the constant of the sup bound. -/
lemma p1prop_smEx_dist (ξ ξ₀ : (p1H0 hA δ h0 hmono) 0) (y : S2) :
    dist (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) y) (p1SmEx (p1H0Sec hA δ h0 hmono ξ₀.1) y) ≤
      p1IncK A * ‖ξ - ξ₀‖ := by
  refine (p1prop_ex_dist y _ _).trans ?_
  have hs := p1H0Sec_spec hA δ h0 hmono (ξ - ξ₀).1
  have hb := p1_incD_sup_bound hs.1 hs.2 y
  have e : p1H0Sec hA δ h0 hmono (ξ - ξ₀).1 y =
      p1H0Sec hA δ h0 hmono ξ.1 y - p1H0Sec hA δ h0 hmono ξ₀.1 y := by
    rw [← p1H0Ev_apply, ← p1H0Ev_apply, ← p1H0Ev_apply, ← map_sub]
    rfl
  rw [e, map_sub] at hb
  exact hb

/-- **The smooth chart near a marked point**: for `(p, ξ)` near `(c₀, ξ₀)` and `y` near `eᵢ`,
`M_p ∘ ex_id(ξ)(y)` is `ε`-close to `pᵢ`. -/
theorem p1prop_sm_near (c₀ : p1Conf3) (ξ₀ : (p1H0 hA δ h0 hmono) 0) (i : Fin 3) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ > 0, ∃ δ' > 0, ∀ (p : p1Conf3) (ξ : (p1H0 hA δ h0 hmono) 0), dist p c₀ < ρ →
      ‖ξ - ξ₀‖ < ρ → ∀ y : S2, dist y (pt i) < δ' →
        dist (p1SmU hA δ h0 hmono p ξ y) (p1Pt p i) < ε := by
  have hF : ContinuousAt (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) (c₀, pt i) :=
    contMDiff_p1Mob.continuous.continuousAt
  obtain ⟨η₁, hη₁, hball⟩ := Metric.continuousAt_iff.1 hF (ε / 2) (half_pos hε)
  have hF' : ∀ p z, dist p c₀ < η₁ → dist z (pt i) < η₁ →
      dist (p1Mob p z) (p1Pt c₀ i) < ε / 2 := fun p z hp hz => by
    have h := hball (x := (p, z)) (by rw [Prod.dist_eq]; exact max_lt hp hz)
    simpa [p1Mob_eval] using h
  have hex := (p1prop_smEx_continuous hA δ h0 hmono ξ₀).continuousAt (x := pt i)
  obtain ⟨δ', hδ', hex'⟩ := Metric.continuousAt_iff.1 hex (η₁ / 2) (half_pos hη₁)
  rw [p1prop_smEx_pt hA δ h0 hmono ξ₀ i] at hex'
  set K := p1IncK A with hK
  have hK0 : 0 ≤ K := p1IncK_nonneg A
  refine ⟨min η₁ (η₁ / 2 / (K + 1)), lt_min hη₁ (by positivity), δ', hδ', ?_⟩
  intro p ξ hp hξ y hy
  have hp' : dist p c₀ < η₁ := hp.trans_le (min_le_left _ _)
  have hξ' : ‖ξ - ξ₀‖ < η₁ / 2 / (K + 1) := hξ.trans_le (min_le_right _ _)
  have h1 : dist (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) y)
      (p1SmEx (p1H0Sec hA δ h0 hmono ξ₀.1) y) < η₁ / 2 := by
    refine (p1prop_smEx_dist hA δ h0 hmono ξ ξ₀ y).trans_lt ?_
    have hK1 : 0 < K + 1 := by linarith
    calc K * ‖ξ - ξ₀‖ ≤ (K + 1) * ‖ξ - ξ₀‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (K + 1) * (η₁ / 2 / (K + 1)) := mul_lt_mul_of_pos_left hξ' hK1
      _ = η₁ / 2 := by field_simp
  have h2 := hex' hy
  have hz : dist (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) y) (pt i) < η₁ := by
    have := dist_triangle (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) y)
      (p1SmEx (p1H0Sec hA δ h0 hmono ξ₀.1) y) (pt i)
    linarith
  have h3 := hF' p _ hp' hz
  have h4 := hF' p (pt i) hp' (by rw [dist_self]; exact hη₁)
  rw [p1Mob_eval] at h4
  have e : p1SmU hA δ h0 hmono p ξ y = p1Mob p (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) y) := rfl
  rw [e]
  have := dist_triangle (p1Mob p (p1SmEx (p1H0Sec hA δ h0 hmono ξ.1) y)) (p1Pt c₀ i) (p1Pt p i)
  rw [dist_comm (p1Pt c₀ i)] at this
  linarith

end SmNear

/-! ## 4. The Möbius normalization of `S_a` as `a → 0` -/

section MobLim

/-- **The scaling `χ ↦ l χ` as a holomorphic automorphism of `S²`**, `l ≠ 0`. -/
def p1propScAut (l : ℂ) (hl : l ≠ 0) : HolAutS2 where
  φ := sdlJ_scale l hl
  ψ := (sdlJ_scale l hl).symm
  smooth_φ := (sdlJ_scale l hl).contMDiff
  smooth_ψ := (sdlJ_scale l hl).symm.contMDiff
  left y := (sdlJ_scale l hl).symm_apply_apply y
  right y := (sdlJ_scale l hl).apply_symm_apply y
  holo y v := (congrArg (fun L => L v) (sdlJ_scale_holo hl y)).symm

/-- A point of `Conf₃(S²)` from an injective triple. -/
def p1propConf (f : Fin 3 → S2) (hf : Injective f) : p1Conf3 :=
  ⟨(f 0, f 1, f 2), fun h => absurd (hf h) (by decide), fun h => absurd (hf h) (by decide),
    fun h => absurd (hf h) (by decide)⟩

lemma p1Pt_p1propConf (f : Fin 3 → S2) (hf : Injective f) (i : Fin 3) :
    p1Pt (p1propConf f hf) i = f i := by
  fin_cases i <;> rfl

lemma p1prop_aut_injective (Φ : HolAutS2) : Injective Φ.φ := fun y y' h => by
  rw [← Φ.left y, ← Φ.left y', h]

/-- **`M_{Φ ∘ p}⁻¹ ∘ Φ = M_p⁻¹`** for a holomorphic automorphism `Φ` (uniqueness of `M`). -/
theorem p1prop_mobInv_aut (p : p1Conf3) (Φ : HolAutS2)
    (hinj : Injective (Φ.φ ∘ p1Pt p)) (y : S2) :
    p1MobInv (p1propConf (Φ.φ ∘ p1Pt p) hinj) (Φ.φ y) = p1MobInv p y := by
  have hU := p1Mob_unique (p1propConf (Φ.φ ∘ p1Pt p) hinj) (p1MAutComp (p1MobAut p) Φ)
    fun i => by
      rw [p1Pt_p1propConf]
      change Φ.φ (p1Mob p (pt i)) = Φ.φ (p1Pt p i)
      rw [p1Mob_eval]
  have e : p1Mob (p1propConf (Φ.φ ∘ p1Pt p) hinj) (p1MobInv p y) = Φ.φ y := by
    rw [← hU]
    change Φ.φ (p1Mob p (p1MobInv p y)) = Φ.φ y
    rw [p1Mob_p1MobInv]
  rw [← e, p1MobInv_p1Mob]

/-- The four points `(y, -e₂, e₂, e₀)` indexed by the marked points `nodeSa_marked`. -/
def p1propG (y : S2) : Fin 4 → S2 := ![y, -pt 2, pt 2, pt 0]

lemma p1prop_lab_cases (s i : Fin 3) :
    p1NLab s i = 0 ∨ p1NLab s i = 2 ∨ p1NLab s i = 3 := by
  fin_cases s <;> fin_cases i <;> simp [p1NLab, p1NLabFun]

lemma p1prop_lab_eq_zero (s i : Fin 3) (h : p1NLab s i = 0) : i = p1NMain s := by
  apply (p1NLab s).injective
  rw [h, p1NLab_main]

/-- The triple of the labels of the stratum `s` read in `p1propG y`. -/
def p1propT (s : Fin 3) (y : S2) : S2 × S2 × S2 :=
  (p1propG y (p1NLab s 0), p1propG y (p1NLab s 1), p1propG y (p1NLab s 2))

lemma p1prop_G_dist (s i : Fin 3) (y y' : S2) :
    dist (p1propG y (p1NLab s i)) (p1propG y' (p1NLab s i)) ≤ dist y y' := by
  rcases p1prop_lab_cases s i with h | h | h <;> rw [h] <;>
    simp [p1propG, dist_nonneg]

lemma p1prop_T_dist (s : Fin 3) (y y' : S2) : dist (p1propT s y) (p1propT s y') ≤ dist y y' := by
  simp only [p1propT, Prod.dist_eq]
  exact max_le (p1prop_G_dist s 0 y y') (max_le (p1prop_G_dist s 1 y y') (p1prop_G_dist s 2 y y'))

lemma p1prop_G_lim_injective (s : Fin 3) :
    Injective (fun i => p1propG (-pt 2) (p1NLab s i)) := by
  have h02 : (-pt 2 : S2) ≠ pt 2 := (pt_ne_neg 2).symm
  have h00 : (-pt 2 : S2) ≠ pt 0 := fun h => pt_ne_neg 0 h.symm
  have h20 : (pt 2 : S2) ≠ pt 0 := fun h => absurd (pt_injective h) (by decide)
  intro i j hij
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp_all [p1propG, p1NLab, p1NLabFun, h02.symm, h00.symm, h20.symm]

/-- **The limit triple** `(-e₂, e₂, e₀)` in the order (main, ghost, ghost) of the stratum `s`. -/
def p1propWinf (s : Fin 3) : p1Conf3 :=
  p1propConf (fun i => p1propG (-pt 2) (p1NLab s i)) (p1prop_G_lim_injective s)

lemma p1propWinf_main (s : Fin 3) : p1Pt (p1propWinf s) (p1NMain s) = -pt 2 := by
  rw [p1propWinf, p1Pt_p1propConf, p1NLab_main]
  rfl

/-- `κ(a) = κ(c(a)) ≠ 0` for `0 < |a| < 1/2`. -/
lemma p1prop_kappa_ne {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    nodeSa_kappa (nodeSa_c a) ≠ 0 :=
  nodeSa_kappa_ne_zero (nodeSa_c_ne_zero a) ((nodeSa_norm_c_lt ha0 ha).trans (by norm_num))

/-- **The scaled marked points**: `S_{1/κ}(nodeSa_marked a j) = p1propG (χ⁻¹(1/κ)) j`. -/
lemma p1prop_scale_marked {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (j : Fin 4) :
    sdlJ_scale (nodeSa_kappa (nodeSa_c a))⁻¹ (inv_ne_zero (p1prop_kappa_ne ha0 ha))
        (nodeSa_marked a j) =
      p1propG (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))⁻¹) j := by
  have hk := p1prop_kappa_ne ha0 ha
  fin_cases j
  · change sdlJ_scale _ _ (pt 0) = nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))⁻¹
    rw [← nodeSa_chi_symm_one, sdlJ_scale_chi, mul_one]
  · exact nodeTwo_scale_neg _ _
  · change sdlJ_scale _ _ (pt 2) = pt 2
    rw [← nodeSa_chi_symm_zero, sdlJ_scale_chi, mul_zero]
  · change sdlJ_scale _ _ (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) = pt 0
    rw [sdlJ_scale_chi, inv_mul_cancel₀ hk, nodeSa_chi_symm_one]

/-- `y(a) = J(χ⁻¹(κ(a))) → -e₂` as `a → 0`, `J : z ↦ 1/z`. -/
lemma p1prop_tendsto_y :
    Tendsto (fun a : ℂ => t4kJ 0 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a)))) (𝓝[≠] 0)
      (𝓝 (-pt 2)) := by
  have hk : Tendsto (fun a : ℂ => nodeSa_kappa (nodeSa_c a)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt nodeSa_kappa 0 := by
      unfold nodeSa_kappa
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have h := hc.tendsto.comp p1cm_tendsto_c
    have e : nodeSa_kappa 0 = 0 := by simp [nodeSa_kappa]
    rw [e] at h
    exact h
  have hJ : Continuous (fun z : ℂ => t4kJ 0 (nodeU_chart.symm z)) :=
    (t4kJ 0).continuous.comp (nodeU_chart.continuousOn_symm.comp_continuous continuous_id
      fun z => mem_univ z)
  have h := (hJ.tendsto 0).comp hk
  rw [nodeSa_chi_symm_zero, ← nodeSa_chi_symm_zero, p1ts_J_zero] at h
  exact h

/-- **`M_{W(a)}⁻¹(-e₂) → e_m`** as `a → 0`, `m = p1NMain s` the label of the main sphere and
`-e₂` the image of the stabilization point in the sphere model of `S_a`. -/
theorem p1prop_mobInv_W (s : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ > 0, ∀ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2), ‖a‖ < a₀ →
      dist (p1MobInv (p1nstW s a ha0 ha) (-pt 2)) (pt (p1NMain s)) < ε := by
  have hF : ContinuousAt (fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) (p1propWinf s, -pt 2) :=
    contMDiff_p1MobInv.continuous.continuousAt
  obtain ⟨η₁, hη₁, hball⟩ := Metric.continuousAt_iff.1 hF ε hε
  obtain ⟨a₀, ha₀, hy⟩ := Metric.tendsto_nhdsWithin_nhds.1 p1prop_tendsto_y η₁ hη₁
  refine ⟨a₀, ha₀, fun a ha0 ha haa => ?_⟩
  have hk := p1prop_kappa_ne ha0 ha
  set Φ := p1propScAut (nodeSa_kappa (nodeSa_c a))⁻¹ (inv_ne_zero hk)
  have hinj : Injective (Φ.φ ∘ p1Pt (p1nstW s a ha0 ha)) :=
    (p1prop_aut_injective Φ).comp (p1Pt_injective _)
  have hneg : Φ.φ (-pt 2) = -pt 2 := nodeTwo_scale_neg _ _
  have e := p1prop_mobInv_aut (p1nstW s a ha0 ha) Φ hinj (-pt 2)
  rw [hneg] at e
  rw [← e]
  have hyA : dist (t4kJ 0 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a)))) (-pt 2) < η₁ :=
    hy (mem_compl_singleton_iff.2 ha0) (by rwa [dist_zero_right])
  have hJ : t4kJ 0 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))⁻¹ := by
    rw [p1ts_J_chi hk, one_div]
  rw [hJ] at hyA
  have hval : ((p1propConf (Φ.φ ∘ p1Pt (p1nstW s a ha0 ha)) hinj : p1Conf3) : S2 × S2 × S2) =
      p1propT s (nodeU_chart.symm (nodeSa_kappa (nodeSa_c a))⁻¹) := by
    simp only [p1propConf, p1propT, Function.comp_apply, p1Pt_p1nstW]
    change (sdlJ_scale _ _ (nodeSa_marked a (p1NLab s 0)),
      sdlJ_scale _ _ (nodeSa_marked a (p1NLab s 1)),
      sdlJ_scale _ _ (nodeSa_marked a (p1NLab s 2))) = _
    rw [p1prop_scale_marked ha0 ha, p1prop_scale_marked ha0 ha, p1prop_scale_marked ha0 ha]
  have hlim : ((p1propWinf s : p1Conf3) : S2 × S2 × S2) = p1propT s (-pt 2) := rfl
  have hd : dist (p1propConf (Φ.φ ∘ p1Pt (p1nstW s a ha0 ha)) hinj) (p1propWinf s) < η₁ := by
    rw [Subtype.dist_eq, hval, hlim]
    exact (p1prop_T_dist s _ _).trans_lt hyA
  have h := hball (x := (p1propConf (Φ.φ ∘ p1Pt (p1nstW s a ha0 ha)) hinj, -pt 2))
    (by rw [Prod.dist_eq, dist_self]; exact max_lt hd hη₁)
  have e2 : p1MobInv (p1propWinf s) (-pt 2) = pt (p1NMain s) := by
    rw [← p1propWinf_main s, p1MobInv_eval]
  simp only at h
  rwa [e2] at h

end MobLim

end GWMemoir
