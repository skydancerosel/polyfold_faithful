import GWMemoir.G1YB4
import GWMemoir.GwIsoPairShape

/-!
# The shapes of the domains: the nodal sphere, the glued tori `S_a` and the tori `T_τ`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (p. 75) for the
domains of genus `1` with one marked point.

* `g1yf_nd a`, `|a| < 1/2`: the nodal sphere for `a = 0` and the glued torus `S_a` for `a ≠ 0`.
* `g1yf_sphere_not_iso`: the nodal sphere is not isomorphic to a torus `T_τ`;
  **`g1yf_nd_iso_eq`**: `S_a ≅ S_{a'}` only for `a = a'`, the nodal sphere included.
* `g1yf_shift`: for `a_k → a ≠ 0` there are integers `m_k` with `τ(a_k) + m_k i → τ(a)`.
* **`g1yf_nd_tor_lim`**: if `a_k → a`, `τ_k → τ` and `S_{a_k} ≅ T_{τ_k}`, then `S_a ≅ T_τ`; in
  particular `a ≠ 0`.  `g1yf_tor_tor_lim`, `g1yf_nd_nd_lim`: the same for two tori `T_τ` and for two
  surfaces `S_a`.
* `g1yf_neg_card`: for `Re τ > 1` the torus `T_τ` has two automorphisms.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. The family `S_a`, `|a| < 1/2`, with `S_0` the nodal sphere -/

/-- **The domains of the node chart**: the nodal sphere for `a = 0`, the torus `S_a` for `a ≠ 0`. -/
def g1yf_nd (a : ℂ) (h : ‖a‖ < 1 / 2) : NodalSurface 1 :=
  if h0 : a = 0 then sphereNode else gwIsoT_surf h0 h

lemma g1yf_nd_zero {a : ℂ} (h : ‖a‖ < 1 / 2) (h0 : a = 0) : g1yf_nd a h = sphereNode :=
  dif_pos h0

lemma g1yf_nd_ne {a : ℂ} (h : ‖a‖ < 1 / 2) (h0 : a ≠ 0) : g1yf_nd a h = gwIsoT_surf h0 h :=
  dif_neg h0

lemma g1yf_nodes_eq_empty {X Y : NodalSurface 1} (f : X.Iso Y) (h : Y.nodes = ∅) : X.nodes = ∅ :=
  image_eq_empty.1 (f.nodes.trans h)

/-- A surface without nodes is not isomorphic to the nodal sphere. -/
lemma g1yf_sphere_not_iso' {Y : NodalSurface 1} (h : Y.nodes = ∅) (f : sphereNode.Iso Y) : False :=
  singleton_ne_empty _ (g1yf_nodes_eq_empty f h)

/-- **The nodal sphere is not isomorphic to a torus `T_τ`.** -/
theorem g1yf_sphere_not_iso (τ : G1ybSh) : IsEmpty (sphereNode.Iso (g1yb_surf τ)) :=
  ⟨g1yf_sphere_not_iso' (g1yb_surf_nodes τ)⟩

/-- **`S_a ≅ S_{a'}` only for `a = a'`**, the nodal sphere `a = 0` included. -/
theorem g1yf_nd_iso_eq {a a' : ℂ} (h : ‖a‖ < 1 / 2) (h' : ‖a'‖ < 1 / 2)
    (f : (g1yf_nd a h).Iso (g1yf_nd a' h')) : a = a' := by
  by_cases h0 : a = 0 <;> by_cases h0' : a' = 0
  · rw [h0, h0']
  · rw [g1yf_nd_zero h h0, g1yf_nd_ne h' h0'] at f
    exact (g1yf_sphere_not_iso' rfl f).elim
  · rw [g1yf_nd_ne h h0, g1yf_nd_zero h' h0'] at f
    exact (g1yf_sphere_not_iso' rfl f.symm).elim
  · rw [g1yf_nd_ne h h0, g1yf_nd_ne h' h0'] at f
    exact (g1yb_saSa_cases h0 h h0' h' f).1

/-- A surface `S_a` which is isomorphic to a torus `T_τ` has `a ≠ 0`. -/
theorem g1yf_nd_ne_of_iso {a : ℂ} (h : ‖a‖ < 1 / 2) {τ : G1ybSh}
    (f : (g1yf_nd a h).Iso (g1yb_surf τ)) : a ≠ 0 := by
  intro h0
  rw [g1yf_nd_zero h h0] at f
  exact (g1yf_sphere_not_iso τ).false f

/-! ## 2. Limits of shapes -/

/-- **For `a_k → a ≠ 0` the shapes of `S_{a_k}` converge to that of `S_a`** after a translation by
integral multiples of `i`. -/
theorem g1yf_shift {a : ℕ → ℂ} {a₀ : ℂ} (h0 : ∀ k, a k ≠ 0) (h : ∀ k, ‖a k‖ < 1 / 2)
    (h0' : a₀ ≠ 0) (h' : ‖a₀‖ < 1 / 2) (ha : Tendsto a atTop (𝓝 a₀)) :
    ∃ m : ℕ → ℤ, Tendsto (fun k => g1yb_tr (m k) • g1yb_sa (a k)) atTop (𝓝 (g1yb_sa a₀)) := by
  choose n hn using fun k => gwIsoPa_theta_int h0' (h0 k)
  refine ⟨fun k => -n k, g1yb_isOpenEmbedding_val.tendsto_nhds_iff.2 ?_⟩
  have hθ : Tendsto (fun k => gwIsoPa_theta a₀ (a k)) atTop (𝓝 (glTwist a₀)) := by
    have hc : ContinuousAt (gwIsoPa_theta a₀) a₀ :=
      (gwIsoPa_theta_contDiffOn a₀).continuousOn.continuousAt
        ((gwIsoPa_isOpen_V a₀).mem_nhds (gwIsoPa_mem_V h0'))
    rw [← gwIsoPa_theta_self h0']
    exact hc.tendsto.comp ha
  have hL : Tendsto (fun k => glLength (a k) + 2) atTop (𝓝 (glLength a₀ + 2)) :=
    ((continuousAt_glLength h0').tendsto.comp ha).add_const 2
  have e : ∀ k, (g1yb_tr (-n k) • g1yb_sa (a k)).1 =
      ((glLength (a k) + 2 : ℝ) : ℂ) + ((gwIsoPa_theta a₀ (a k) : ℝ) : ℂ) * Complex.I := fun k => by
    rw [g1yb_tr_smul]
    apply Complex.ext
    · simp [g1yb_sa_re (h0 k) (h k)]
    · simp [g1yb_sa_im, hn k]
  have e0 : (g1yb_sa a₀).1 =
      ((glLength a₀ + 2 : ℝ) : ℂ) + ((glTwist a₀ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [g1yb_sa_re h0' h']
    · simp [g1yb_sa_im]
  change Tendsto (fun k => (g1yb_tr (-n k) • g1yb_sa (a k)).1) atTop (𝓝 (g1yb_sa a₀).1)
  simp only [e]
  rw [e0]
  exact ((Complex.continuous_ofReal.tendsto _).comp hL).add
    (((Complex.continuous_ofReal.tendsto _).comp hθ).mul_const _)

/-- **Limits of isomorphic pairs `S_{a_k} ≅ T_{τ_k}`**: if `a_k → a` and `τ_k → τ`, then
`S_a ≅ T_τ`.  For `a = 0` there are no such sequences: a compact set of shapes is not met by the
tori isomorphic to `S_{a_k}` for `k` large. -/
theorem g1yf_nd_tor_lim {a : ℕ → ℂ} {a₀ : ℂ} (h : ∀ k, ‖a k‖ < 1 / 2) (h' : ‖a₀‖ < 1 / 2)
    (ha : Tendsto a atTop (𝓝 a₀)) {τ : ℕ → G1ybSh} {τ₀ : G1ybSh} (hτ : Tendsto τ atTop (𝓝 τ₀))
    (H : ∀ k, Nonempty ((g1yf_nd (a k) (h k)).Iso (g1yb_surf (τ k)))) :
    Nonempty ((g1yf_nd a₀ h').Iso (g1yb_surf τ₀)) := by
  have h0 : ∀ k, a k ≠ 0 := fun k => let ⟨f⟩ := H k; g1yf_nd_ne_of_iso (h k) f
  have H' : ∀ k, Nonempty ((gwIsoT_surf (h0 k) (h k)).Iso (g1yb_surf (τ k))) := fun k => by
    rw [← g1yf_nd_ne (h k) (h0 k)]; exact H k
  by_cases h0' : a₀ = 0
  · subst h0'
    obtain ⟨k, hk⟩ := (g1yb_sa_away_seq hτ.isCompact_insert_range h0 h ha
      fun k => mem_insert_of_mem _ (mem_range_self k)).exists
    exact (hk.false (H' k).some).elim
  · obtain ⟨m, hm⟩ := g1yf_shift h0 h h0' h' ha
    choose A hA using fun k => (⟨_, ((g1yb_saEquiv (h0 k) (h k) (τ k)).symm (H' k).some).2⟩ :
      ∃ A : SL2, A • g1yb_sa (a k) = τ k)
    obtain ⟨B, hB, -⟩ := g1yb_proper (A := fun k => A k * (g1yb_tr (m k))⁻¹) hm hτ fun k => by
      rw [mul_smul, inv_smul_smul, hA]
    rw [g1yf_nd_ne h' h0']
    exact ⟨g1yb_saEquiv h0' h' τ₀ ⟨B, hB⟩⟩

/-- **Limits of isomorphic pairs `T_{τ_k} ≅ T_{τ'_k}`.** -/
theorem g1yf_tor_tor_lim {τ τ' : ℕ → G1ybSh} {τ₀ τ₀' : G1ybSh} (hτ : Tendsto τ atTop (𝓝 τ₀))
    (hτ' : Tendsto τ' atTop (𝓝 τ₀'))
    (H : ∀ k, Nonempty ((g1yb_surf (τ k)).Iso (g1yb_surf (τ' k)))) :
    Nonempty ((g1yb_surf τ₀).Iso (g1yb_surf τ₀')) :=
  let ⟨g, _⟩ := g1yb_proper_iso (fun k => (H k).some) hτ hτ'
  ⟨g⟩

/-- **Limits of isomorphic pairs `S_{a_k} ≅ S_{a'_k}`.** -/
theorem g1yf_nd_nd_lim {a a' : ℕ → ℂ} {a₀ a₀' : ℂ} (h : ∀ k, ‖a k‖ < 1 / 2)
    (h' : ∀ k, ‖a' k‖ < 1 / 2) (h₀ : ‖a₀‖ < 1 / 2) (h₀' : ‖a₀'‖ < 1 / 2)
    (ha : Tendsto a atTop (𝓝 a₀)) (ha' : Tendsto a' atTop (𝓝 a₀'))
    (H : ∀ k, Nonempty ((g1yf_nd (a k) (h k)).Iso (g1yf_nd (a' k) (h' k)))) :
    Nonempty ((g1yf_nd a₀ h₀).Iso (g1yf_nd a₀' h₀')) := by
  have e : a = a' := funext fun k => g1yf_nd_iso_eq (h k) (h' k) (H k).some
  subst e
  obtain rfl := tendsto_nhds_unique ha ha'
  exact ⟨NodalSurface.Iso.refl _⟩

/-! ## 3. Automorphisms -/

/-- The nodal sphere is stable. -/
theorem g1yf_sphere_finite : Finite (sphereNode.Iso sphereNode) :=
  Nat.finite_of_card_ne_zero (by rw [gwIso_sphereNode_card]; norm_num)

/-- **For `Re τ > 1` the torus `T_τ` has exactly two automorphisms**, `1` and `-1`. -/
theorem g1yf_neg_card {τ : G1ybSh} (h : 1 < τ.1.re) :
    Nat.card ((g1yb_surf τ).Iso (g1yb_surf τ)) = 2 := by
  rw [← Nat.card_congr (g1yb_autEquiv τ), Nat.card_eq_two_iff]
  refine ⟨1, ⟨-1, g1yb_neg_one_mem_stab τ⟩, fun e => ?_, eq_univ_of_forall fun A => ?_⟩
  · have := congrArg (fun A : MulAction.stabilizer SL2 τ => A.1.1 0 0) e
    simp at this
  · rcases g1yb_large_stab h (MulAction.mem_stabilizer_iff.1 A.2) with h1 | h1
    · exact Or.inl (Subtype.ext h1)
    · exact Or.inr (Subtype.ext h1)

end GWMemoir
