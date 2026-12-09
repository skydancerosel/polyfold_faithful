import GWMemoir.Torus4GlobZ3
import GWMemoir.Torus4GlobM1
import GWMemoir.Torus4GlobR4e
import GWMemoir.TorusEvalMap

/-!
# The nodal charts of `Z_{0,4}(T^{2n})` near `a = 0`: scaling the sections and the lifts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (the section spaces of
p. 66), §3.3 (Lemma 3.17, pp. 72–74), for the nodal charts of `GWMemoir.Torus4Glob`.

The parameter set `O_q` of a nodal chart is the set of `(a, v)` in the splicing core with
`‖v‖ < r_q / (K + 1)`.  The core is a cone in `v` (`π_a` is linear), so `(a, s v)` lies in `O_q`
as soon as `‖s v‖` stays below the radius (`t4pSc`).  The section of `(a, s v)` is `s η_{(a,v)}`
(`t4p_eta_sc`), and the glued map of `s η` over `a ≠ 0` is `φ_q(q) + s ⊕_a η ∘ Ψ_a⁻¹`.  So the
lift `ξ_p = φ_q(q) + ⊕_a η_p ∘ Ψ_a⁻¹` of `GWMemoir.Torus4GlobM1` is affine along these rays:
`ξ_{(a, s v)} = s ξ_{(a, v)} + (1 - s) φ_q(q)` (**`t4p_xi_sc`**).

* `t4p_lift_tendsto`: in the quotient of a normed group by a uniformly separated subgroup, a
  sequence converging in the quotient has lifts converging to a given lift of the limit.
* `t4pSc`, `t4pZ` (the point `(a, 0)`), `t4p_eta_sc`, `t4p_eta_z`, `nodeSec_G_smul`.
* **`t4p_xi_sc`**, `t4p_xi_z`: the lift along the rays, and at `v = 0` the constant `φ_q(q)`.
* `t4p_xi_pt`: `ξ_p(-e₂) = φ_q(q) + η_p(e₁)`, so `‖ξ_p(-e₂) - φ_q(q)‖ < r_q`.
* `t4p_tau_mk`: the second component of `τ(p) = (λ(a), [ξ_p])` is the class of the lift of
  `GWMemoir.Torus4GlobM1`, whatever the choice of `ξ` in `T4gNodeSmSc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Lifting a convergent sequence from a quotient by a separated subgroup -/

section Lift

variable {G : Type*} [NormedAddCommGroup G]

/-- **Lifts of a convergent sequence in `G / S`**, `S` uniformly separated: if `[u_k] → [x]`,
there are `w_k ∈ u_k + S` with `w_k → x`. -/
theorem t4p_lift_tendsto (S : AddSubgroup G) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ v ∈ S, v ≠ 0 → r ≤ ‖v‖) {u : ℕ → G} {x : G}
    (hu : Tendsto (fun k => (QuotientAddGroup.mk (u k) : G ⧸ S)) atTop
      (𝓝 (QuotientAddGroup.mk x))) :
    ∃ w : ℕ → G, (∀ k, -u k + w k ∈ S) ∧ Tendsto w atTop (𝓝 x) := by
  classical
  have key : ∀ ε > 0, ∀ᶠ k in atTop, ∃ y, dist y x < ε ∧ -u k + y ∈ S := by
    intro ε hε
    have hO : IsOpen ((QuotientAddGroup.mk : G → G ⧸ S) '' Metric.ball x ε) :=
      QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
    filter_upwards [hu (hO.mem_nhds ⟨x, Metric.mem_ball_self hε, rfl⟩)] with k hk
    obtain ⟨y, hy, hyk⟩ := hk
    exact ⟨y, hy, QuotientAddGroup.eq.1 hyk.symm⟩
  let w : ℕ → G := fun k =>
    if h : ∃ y, dist y x < r / 2 ∧ -u k + y ∈ S then h.choose else u k
  refine ⟨w, fun k => ?_, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  · simp only [w]
    split_ifs with h
    · exact h.choose_spec.2
    · rw [neg_add_cancel]; exact S.zero_mem
  · filter_upwards [key (min ε (r / 2)) (lt_min hε (half_pos hr))] with k hk
    obtain ⟨y, hy, hyS⟩ := hk
    have h : ∃ y, dist y x < r / 2 ∧ -u k + y ∈ S :=
      ⟨y, lt_of_lt_of_le hy (min_le_right _ _), hyS⟩
    have hw : w k = h.choose := dif_pos h
    have hd : dist (w k) x < r / 2 := hw ▸ h.choose_spec.1
    have hS : -u k + w k ∈ S := hw ▸ h.choose_spec.2
    have hmem : w k - y ∈ S := by
      have := S.sub_mem hS hyS
      rwa [show -u k + w k - (-u k + y) = w k - y by abel] at this
    have hlt : ‖w k - y‖ < r := by
      rw [← dist_eq_norm]
      calc dist (w k) y ≤ dist (w k) x + dist x y := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by
            rw [dist_comm x y]
            exact add_lt_add hd (lt_of_lt_of_le hy (min_le_right _ _))
        _ = r := add_halves r
    have h0 : w k - y = 0 := by
      by_contra hne
      exact absurd (hsep _ hmem hne) (not_le.2 hlt)
    rw [sub_eq_zero.1 h0]
    exact lt_of_lt_of_le hy (min_le_left _ _)

end Lift

/-! ## 2. The rays `s ↦ (a, s v)` in `O_q` -/

section Ray

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {q : Q} {J : AlmostComplexStructure E E}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} {hsm : NeckSmooth A}
  {G : GlueDataN A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {hA : IsStdNeck A} {hδ : ∀ m, δ m < 2 * Real.pi} {hδ0 : 0 < δ 0} {hG : GlueCharts A}
  {β : ℝ → ℝ} {hβ : Neck.IsCutoff β}

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ

/-- **The point `(a, s v)` of `O_q`**, for `p = (a, v) ∈ O_q` and `‖s v‖` below the radius. -/
def t4pSc (p : OQ) (s : ℝ) (hs : ‖s • p.1.2‖ < saQRad (E := E) q) : OQ :=
  ⟨(p.1.1, s • p.1.2), ⟨p.2.1.1, by
    change (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).proj p.1.1 (s • p.1.2) = s • p.1.2
    rw [map_smul]
    exact congrArg (s • ·) p.2.1.2⟩, hs⟩

lemma t4pSc_a (p : OQ) (s : ℝ) (hs : ‖s • p.1.2‖ < saQRad (E := E) q) :
    (t4pSc p s hs).1.1 = p.1.1 := rfl

lemma t4pSc_v (p : OQ) (s : ℝ) (hs : ‖s • p.1.2‖ < saQRad (E := E) q) :
    (t4pSc p s hs).1.2 = s • p.1.2 := rfl

/-- `‖s v‖ < r` for `|s| ≤ 1`. -/
lemma t4pSc_lt (p : OQ) {s : ℝ} (hs : |s| ≤ 1) : ‖s • p.1.2‖ < saQRad (E := E) q := by
  rw [norm_smul, Real.norm_eq_abs]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs) p.2.2

/-- **The point `(a, 0)` of `O_q`**, `|a| < a₁`. -/
def t4pZ (a : ℂ) (ha : ‖a‖ < saA1 hG) : OQ :=
  ⟨(a, 0), ⟨ha, by
    change (saSplicing J hsm G δ h0 hmono hA hδ hδ0 hG hβ).proj a 0 = 0
    exact map_zero _⟩, by
    change ‖(0 : (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0)‖ < saQRad (E := E) q
    rw [norm_zero]
    exact saQRad_pos (E := E) q⟩

lemma t4p_eta_cont (p : OQ) : Continuous (saQEta p) :=
  (nodeQ_isContSection_const (nodeQ_c (E := E) q) _).1 (saQEta_spec p).1

/-- **The section of `(a, s v)` is `s η_{(a, v)}`.** -/
theorem t4p_eta_sc (p : OQ) (s : ℝ) (hs : ‖s • p.1.2‖ < saQRad (E := E) q) :
    saQEta (t4pSc p s hs) = s • saQEta p :=
  t4z_eq_of_isRep (t4p_eta_cont _) ((t4p_eta_cont p).const_smul s)
    (saQEta_spec (t4pSc p s hs)).2.2.1 ((saQEta_spec p).2.2.1.smul s)

/-- **The section of `(a, 0)` is `0`.** -/
theorem t4p_eta_z (a : ℂ) (ha : ‖a‖ < saA1 hG) :
    saQEta (t4pZ (q := q) (J := J) (hsm := hsm) (G := G) (h0 := h0) (hmono := hmono) (hA := hA)
      (hδ := hδ) (hδ0 := hδ0) (hβ := hβ) a ha) = 0 :=
  t4z_eq_of_isRep (t4p_eta_cont _) continuous_const (saQEta_spec _).2.2.1 isRep_zero

end Ray

/-! ## 3. The lift along the rays -/

section Xi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The glued section read on the sphere is linear in `η`. -/
lemma nodeSec_G_smul (β : ℝ → ℝ) (a : ℂ) (s : ℝ) (η : twoSpheres.S → E) (y : S2) :
    nodeSec_G β a (s • η) y = s • nodeSec_G β a η y := by
  unfold nodeSec_G
  split_ifs
  · rfl
  · rfl
  · erw [Pi.smul_apply, Pi.smul_apply]
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm s, mul_comm s]

lemma nodeSec_G_zero (β : ℝ → ℝ) (a : ℂ) (y : S2) :
    nodeSec_G β a (0 : twoSpheres.S → E) y = 0 := by
  have h := nodeSec_G_smul β a 0 (0 : twoSpheres.S → E) y
  rwa [zero_smul, zero_smul] at h

/-- The glued map on the sphere is affine in `η`: `u(s η) = s u(η) + (1 - s) q`. -/
lemma nodeSec_u_smul (β : ℝ → ℝ) (a : ℂ) (q : E) (s : ℝ) (η : twoSpheres.S → E) :
    nodeSec_u β a q (s • η) = s • nodeSec_u β a q η + (1 - s) • fun _ : S2 => q := by
  funext y
  simp only [nodeSec_u, Pi.add_apply, Pi.smul_apply, nodeSec_G_smul]
  module

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c : Fin N → T4gNode L} {j : Fin N}

local notation "OQ" => t4gOQ L hsq (c j)
local notation "XI" => t4mXi L hsq As δs h0s hmonos c j
local notation "CST" => cstSc0 (A := As) δs h0s hmonos

/-- **The lift is affine along the rays**: `ξ_{(a, s v)} = s ξ_{(a, v)} + (1 - s) φ_q(q)`. -/
theorem t4p_xi_sc (p : OQ) (ha : p.1.1 ≠ 0) (s : ℝ) (hs : ‖s • p.1.2‖ < saQRad (E := E) (c j).q) :
    XI (t4pSc p s hs) = s • XI p + (1 - s) • CST (nodeQ_c (c j).q) := by
  apply torusEta_injective
  rw [t4mXi_eta (t4pSc p s hs) ha, torusEta_add, torusEta_smul, torusEta_smul, torusEta_cst,
    t4mXi_eta p ha, t4p_eta_sc]
  exact nodeSec_u_smul _ _ _ s _

/-- **The lift at `(a, 0)`, `a ≠ 0`, is the constant `φ_q(q)`.** -/
theorem t4p_xi_z (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < saA1 (c j).hG) :
    XI (t4pZ a ha) = CST (nodeQ_c (c j).q) := by
  apply torusEta_injective
  rw [t4mXi_eta _ ha0, torusEta_cst, t4p_eta_z]
  funext y
  simp only [nodeSec_u]
  change nodeQ_c (c j).q + nodeSec_G _ a 0 _ = _
  rw [nodeSec_G_zero, add_zero]

/-- **The value of the lift at `-e₂`**: `ξ_p(-e₂) = φ_q(q) + η_p(e₁)` (the Möbius map `M_c⁻¹`
sends `-e₂` to `e₁ = χ⁻¹(i)`, where the cut-off of the first sphere is `1`). -/
theorem t4p_xi_pt (p : OQ) (ha : p.1.1 ≠ 0) :
    torusEta (XI p) (-pt 2) = nodeQ_c (c j).q + saQEta p (Sum.inl (pt 1)) := by
  rw [t4mXi_eta p ha]
  simp only [nodeSec_u]
  congr 1
  have hm : nodeSa_mobInv (nodeSa_c p.1.1) (-pt 2) = pt 1 := by simp [nodeSa_mobInv]
  rw [hm]
  have hR := Neck.four_lt_glLength ha (saQCore_half p)
  have hb : nodeSec_b Neck.stdCutoff (Neck.glLength p.1.1) (nodeU_chart (pt 1)) = 1 := by
    rw [nodeU_chart_pt1]
    refine nodeSec_b_eq_one Neck.isCutoff_stdCutoff Complex.I_ne_zero ?_
    rw [Complex.norm_I]
    exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h1 : nodeU_chart (pt 1) ≠ 0 := by rw [nodeU_chart_pt1]; exact Complex.I_ne_zero
  rw [nodeSec_G, if_neg (pt_ne_neg 1), if_neg h1, hb, sub_self, zero_smul, add_zero, one_smul]

/-- `‖ξ_p(-e₂) - φ_q(q)‖ < r_q`. -/
theorem t4p_xi_pt_lt (p : OQ) (ha : p.1.1 ≠ 0) :
    ‖torusEta (XI p) (-pt 2) - nodeQ_c (c j).q‖ < nodeQ_r E (c j).q := by
  rw [t4p_xi_pt L p ha, add_sub_cancel_left]
  exact saQ_small p _

end Xi

/-! ## 4. The class of the lift in `E₀ / Λ'` -/

section Mk

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c : Fin N → T4gNode L} {j : Fin N}

local notation "OQ" => t4gOQ L hsq (c j)
local notation "XI" => t4mXi L hsq As δs h0s hmonos c j

/-- The constant lattice sections lie in `Λ'`. -/
lemma t4p_cst_mem {l : E} (hl : l ∈ L.Λ) :
    cstSc0 (A := As) δs h0s hmonos l ∈ torusLat L As δs h0s hmonos :=
  AddSubgroup.mem_map.2 ⟨l, hl, rfl⟩

/-- **The class of any lift of `u_p` is the class of the lift `ξ_p` of
`GWMemoir.Torus4GlobM1`.** -/
theorem t4p_tau_mk {ξ : OQ → (secSc As δs h0s hmonos) 0}
    (hξ : ∀ p : OQ, p.1.1 ≠ 0 →
      torusPi L ∘ torusEta (ξ p) = nodeQ_u (c j).q Neck.stdCutoff p.1.1 (saQEta p))
    (p : OQ) (ha : p.1.1 ≠ 0) :
    (QuotientAddGroup.mk (ξ p) : TorusX L As δs h0s hmonos) = QuotientAddGroup.mk (XI p) := by
  obtain ⟨l, hl, he⟩ := (torusU_eq_iff L (XI p) (ξ p)).1
    (by rw [t4m_lift L hsq As δs h0s hmonos c j p ha, hξ p ha])
  refine QuotientAddGroup.eq.2 ?_
  have h := t4p_cst_mem L (As := As) (δs := δs) (h0s := h0s) (hmonos := hmonos)
    (L.Λ.neg_mem hl)
  rw [map_neg] at h
  rw [he, neg_add_rev, neg_add_cancel_right]
  exact h

end Mk

end GWMemoir
