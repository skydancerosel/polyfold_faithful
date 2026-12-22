import GWMemoir.P1TCa12
import GWMemoir.P1CCa17
import GWMemoir.P1CornerInj

/-!
# The lift between two families with one node, and the conditions on the size

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58),
Lemma 3.15 and Proposition 3.39 (pp. 73, 94), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1tcGood`: the condition on the size of a section over the two spheres: the reading at the neck
  has norm at most `1/4`, and the derivatives of the map at `e₀`, `e₁` are injective;
* **`p1tc1_exists_lift`**: the lift for a source family and a target section of this kind which are
  isomorphic over `a = 0`;
* **`p1tc1_good_T`**, **`p1tc1_good_C`**: the condition holds below a radius, for the sections of a
  chart at `D₁₂₃` and for the sections `p1tcGs a₂ η` of a corner chart, uniformly in `a₂`;
* `p1tc1_nbhd`: near such a section the reading at the neck exists.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

section Good

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)

/-- A reading at the neck of norm at most `1/4`. -/
def P1tcNk (x : (p1NEuSc hA δ h0 hmono hD) 0) : Prop :=
  ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4

/-- **The condition on the size of a section.** -/
def P1tcGood (c : p1Conf3) (x : (p1NEuSc hA δ h0 hmono hD) 0) : Prop :=
  P1tcNk hA hD x ∧ P1tcNd (fun y => p1nnU0 c x (Sum.inl y)) 0 ∧
    P1tcNd (fun y => p1nnU0 c x (Sum.inl y)) 1

/-- **Near a section with a small reading at the neck there is a reading at the neck.** -/
theorem p1tc1_nbhd (hs : ∀ j, A.s0 j = 1) {x₀ : (p1NEuSc hA δ h0 hmono hD) 0}
    (hx₀ : P1tcNk hA hD x₀) : ∃ N : Set ((p1NEuSc hA δ h0 hmono hD) 0), IsOpen N ∧ x₀ ∈ N ∧
      ∀ x ∈ N, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (p1NEta hA δ h0 hmono hD x) ζ := by
  obtain ⟨r, hr, h⟩ := p1ng1_exists_neck hA δ h0 hmono hD fun j => (hs j).ge
  obtain ⟨ζ₀, hN₀, hζ₀⟩ := hx₀
  refine ⟨ball x₀ r, isOpen_ball, mem_ball_self hr, fun x hx => ?_⟩
  obtain ⟨ζ, hN, hζ⟩ := h (x - x₀) (by rwa [← dist_eq_norm])
  have e : p1NEta hA δ h0 hmono hD x₀ + p1NEta hA δ h0 hmono hD (x - x₀) =
      p1NEta hA δ h0 hmono hD x := by
    rw [← p1ce_eta_add, add_sub_cancel]
  have hrep := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  rw [← e] at hrep ⊢
  exact ⟨_, p1cc_neck_add hA (fun j => (hs j).ge) hN₀ hN hrep fun z =>
    lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (hζ₀ z) (hζ z))) (by norm_num)⟩

/-- The derivative condition below a radius. -/
theorem p1tc1_nd_rad (hG : GlueCharts A) (hs : ∀ j, A.s0 j = 1) (c : p1Conf3) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      p1NEta hA δ h0 hmono hD x (Sum.inl (pt 0)) = 0 →
      P1tcNd (fun y => p1nnU0 c x (Sum.inl y)) 0 ∧ P1tcNd (fun y => p1nnU0 c x (Sum.inl y)) 1 := by
  obtain ⟨r, hr, z, κ, hκ, hnd⟩ := p1tt_nondeg_pt hA δ h0 hmono hD 0
    (p1tt_pt0_not_mem_N hG hs) c
  obtain ⟨r', hr', z', κ', hκ', hnd'⟩ := p1tt_nondeg_pt hA δ h0 hmono hD 1
    (p1nl_pt1_not_mem_N hG hs) c
  refine ⟨min r r', lt_min hr hr', fun x hx hη => ?_⟩
  have ht0 : p1nnU0 c x (Sum.inl (pt 0)) = p1Pt c 0 := by
    change p1Mob c (p1NLoc.ex ⟨pt 0, (p1NEta hA δ h0 hmono hD x (Sum.inl (pt 0)) : E2)⟩) = _
    rw [hη]
    exact (congrArg (p1Mob c) (p1NLoc.ex_zero (pt 0))).trans (p1Mob_eval c 0)
  have ht1 : p1nnU0 c x (Sum.inl (pt 1)) = p1Pt c 1 := (p1NMap0_eta p1NLoc hA δ h0 hmono hD c x).1
  refine ⟨⟨z, κ, hκ, ?_⟩, z', κ', hκ', ?_⟩
  · have h := hnd x (hx.trans_le (min_le_left _ _))
    rw [← ht0] at h
    exact h
  · have h := hnd' x (hx.trans_le (min_le_right _ _))
    rw [← ht1] at h
    exact h

/-- **The condition holds below a radius** for the sections of a chart at `D₁₂₃`. -/
theorem p1tc1_good_T (hG : GlueCharts A) (hs : ∀ j, A.s0 j = 1) (c : p1Conf3) :
    ∃ r > 0, ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < r →
      p1NEta hA δ h0 hmono hD x (Sum.inl (pt 0)) = 0 → P1tcGood hA hD c x := by
  obtain ⟨r, hr, h⟩ := p1tc1_nd_rad hA hD hG hs c
  obtain ⟨r', hr', h'⟩ := p1ng1_exists_neck hA δ h0 hmono hD fun j => (hs j).ge
  exact ⟨min r r', lt_min hr hr', fun x hx hη => ⟨h' x (hx.trans_le (min_le_right _ _)),
    h x (hx.trans_le (min_le_left _ _)) hη⟩⟩

end Good

/-! ## 2. The sections of a corner chart -/

section Corner

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

lemma p1tc1_G_le {a : ℂ} {f : twoSpheres.S → E2} {ε : ℝ} (h : ∀ z, ‖f z‖ ≤ ε) (y : S2) :
    ‖nodeSec_G stdCutoff a f y‖ ≤ ε := by
  by_cases hy : y = -pt 2
  · rw [nodeSec_G, if_pos hy]; exact h _
  · obtain ⟨b0, b1⟩ := nodeSec_b_mem isCutoff_stdCutoff (glLength a) (nodeU_chart y)
    rw [p1cg_G_eq _ _ _ hy]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg b0, Real.norm_of_nonneg (sub_nonneg.2 b1)]
    calc _ ≤ nodeSec_b stdCutoff (glLength a) (nodeU_chart y) * ε +
          (1 - nodeSec_b stdCutoff (glLength a) (nodeU_chart y)) * ε :=
          add_le_add (mul_le_mul_of_nonneg_left (h _) b0)
            (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.2 b1))
      _ = ε := by ring

include hσ hs1 in
/-- **The condition holds below a radius for the glued sections of a corner chart**, for all
`a₂`. -/
theorem p1tc1_good_C (c : p1Conf3) : ∃ r > 0, ∀ (ξ : (ntEuSc C) 0) (a : ℂ) (v : (p1ccE1 C) 0),
    ‖ξ‖ < r → p1ccEt1 C v = p1tcGs a (ntocEta C ξ) →
      P1tcGood (p1csA1_isStdNeck C) (p1ccD1 C) c v := by
  obtain ⟨ρ, hρ, N₁, N₂, -, -, -, -, h⟩ := p1cc_exists_adm (C := C) hσ hs1
  obtain ⟨ρ₂, hρ₂, h₂⟩ := p1cc_exists_ghost C (ε := 1 / 4) (by norm_num)
  obtain ⟨r, hr, hnd⟩ := p1tc1_nd_rad (p1csA1_isStdNeck C) (p1ccD1 C) (p1csA1_glueCharts C)
    (p1cc_s0A1 hs1) c
  have hOc : Continuous fun x : (ntEuSc C) 0 => p1ccOA hσ 0 x := (p1ccOA hσ 0).continuous
  obtain ⟨ρ₃, hρ₃, h₃⟩ := Metric.eventually_nhds_iff.1 ((hOc.norm.continuousAt (x := 0)).eventually
    (gt_mem_nhds (by rw [map_zero, norm_zero]; exact hr :
      ‖p1ccOA hσ 0 (0 : (ntEuSc C) 0)‖ < r)))
  refine ⟨min ρ (min ρ₂ ρ₃), lt_min hρ (lt_min hρ₂ hρ₃), fun ξ a v hξ hv => ?_⟩
  have k1 := hξ.trans_le (min_le_left _ _)
  have k2 := hξ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have k3 := hξ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hl : ∀ y, p1ccEt1 C v (Sum.inl y) = p1ccEt1 C (p1ccOA hσ 0 ξ) (Sum.inl y) := fun y => by
    rw [hv, p1ccOA_eta]; rfl
  have hU : ∀ y, p1nnU0 c v (Sum.inl y) = p1nnU0 c (p1ccOA hσ 0 ξ) (Sum.inl y) := fun y =>
    congrArg (fun b : E2 => p1Mob c (p1NLoc.ex ⟨y, b⟩)) (hl y)
  have h0 : p1ccEt1 C (p1ccOA hσ 0 ξ) (Sum.inl (pt 0)) = 0 := by
    rw [← hl, hv]; exact (p1cc_eta_sig hσ ξ).1
  obtain ⟨n0, n1⟩ := hnd _ (h₃ (by rwa [dist_zero_right])) h0
  refine ⟨(h ξ k1).2.2.2 v hl fun y => ?_, ?_, ?_⟩
  · rw [hv]
    refine p1tc1_G_le (fun z => ?_) _
    rcases z with z | z
    · exact (h₂ ξ k2 1 (by decide) _).le
    · exact (h₂ ξ k2 2 (by decide) _).le
  · simp only [hU]; exact n0
  · simp only [hU]; exact n1

end Corner

/-! ## 3. The lift -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGA : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

include hGA hs1 hsB hδ0 hδ hW in
/-- **The lift near a point over `a = 0`** of a source family which is isomorphic there to a target
section, for the target marks `m(K)`. -/
theorem p1tc1_exists_lift {m : ℂ → Fin 3 → ℂ} (hm : P1tcMk m) {c c' : p1Conf3} {S : ScBanach}
    {Us : Set (S 0)} (hUs : IsOpen Us)
    {a : S 0 → ℂ} (has : IsScSmooth (F := ScBanach.const ℂ) Us a)
    {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} (hxs : IsScSmooth Us x)
    {w : S 0 → Fin 3 → ℂ} (hws : IsScSmooth (F := ScBanach.const (Fin 3 → ℂ)) Us w)
    (hadm : ∀ s ∈ Us, P1tcNk hA hD (x s))
    {s₀ : S 0} (hs₀ : s₀ ∈ Us) (ha₀ : a s₀ = 0) {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0}
    (hx₀' : P1tcGood hB hDB c' x₀') (hη : p1NEta hB δ h0 hmono hDB x₀' (Sum.inl (pt 0)) = 0)
    {a' K₀ : ℂ} (hK₀ : K₀ ≠ 0) {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (H : P1tcNF β c (a s₀) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (x s₀))) (w s₀) α)
    (H' : P1tcNF β c' a' (p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB x₀')) (m K₀) α')
    (hiso : Nonempty (α.Iso α')) :
    a' = 0 ∧ ∃ e f : p1Conf3, P1tc1Rel0 hA hD hB hDB c c' (x s₀) x₀' e f ∧
      (∀ i, p1Mob f (p1ttU (m K₀ i)) = p1ttU (w s₀ i)) ∧
      ∃ (N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)) (V : Set (S 0)) (P : S 0 → ℂ × P1tcW)
        (K : S 0 → ℂ) (X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0), V ⊆ Us ∧
        P1tc1Lift hA hD hB hDB hGC hσD hβ m c c' N₂ a x w s₀ x₀' e f K₀ V P K X := by
  obtain ⟨g⟩ := hiso
  obtain ⟨ha', e, f, he, hf, hmk, r1, r2⟩ := p1tc1_rel_of_iso H H' ha₀ g
  have hrel : P1tc1Rel0 hA hD hB hDB c c' (x s₀) x₀' e f := ⟨he, hf, r1, r2⟩
  have t0 : p1nnU0 c' x₀' (Sum.inl (pt 0)) = p1Pt c' 0 := by
    change p1Mob c' (p1NLoc.ex ⟨pt 0, (p1NEta hB δ h0 hmono hDB x₀' (Sum.inl (pt 0)) : E2)⟩) = _
    rw [hη]
    exact (congrArg (p1Mob c') (p1NLoc.ex_zero (pt 0))).trans (p1Mob_eval c' 0)
  have t1 : p1nnU0 c' x₀' (Sum.inl (pt 1)) = p1Pt c' 1 :=
    (p1NMap0_eta p1NLoc hB δ h0 hmono hDB c' x₀').1
  obtain ⟨U, W₀, W₁, hU, hxU, hW₀, hW₁, -, b0, b1, hv⟩ :=
    p1tc1_moved hA hD hGA hs1 (c := c) (x₀ := x s₀) he r1 hx₀'.2.1 hx₀'.2.2
  obtain ⟨N₂, hN₂, hxN, hN⟩ := p1tc1_nbhd hB hDB hsB hx₀'.1
  set U' : Set (S 0) := Us ∩ x ⁻¹' U with hU'
  have hU'o : IsOpen U' := (hxs 0).continuousOn_base.isOpen_inter_preimage hUs hU
  have hU'd := p1nsi_isScDomain hU'o
  have hsub : U' ⊆ Us := inter_subset_left
  have hUd := p1nsi_isScDomain hU
  have hx' := hxs.of_subset hU'd hsub
  obtain ⟨V, P, K, X, hV, L⟩ := p1tc1_lift_full hA hD hGA hs1 hB hDB hGC hσD hsB hδ0 hδ hW hβ hm
    hU'o (has.of_subset hU'd hsub) hx' (hws.of_subset hU'd hsub)
    (hW₀.comp hU'd hUd hx' fun s hs => hs.2) (hW₁.comp hU'd hUd hx' fun s hs => hs.2)
    (fun s hs => ((hv _ hs.2).1).trans t0) (fun s hs => ((hv _ hs.2).2).trans t1)
    ⟨hs₀, hxU⟩ ha₀ hrel b0 b1 hK₀ hmk (fun s hs => hadm s hs.1) hN₂ hN hxN
  exact ⟨ha', e, f, hrel, hmk, N₂, V, P, K, X, hV.trans hsub, L⟩

/-- **A lift gives isomorphisms** of the objects in normal form. -/
theorem P1tc1Lift.iso {hA : IsStdNeck A} {hD : P1NDense hA δ h0 hmono} {hB : IsStdNeck B}
    {hDB : P1NDense hB δ h0 hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B} {hβ : IsCutoff β}
    {m : ℂ → Fin 3 → ℂ} {c c' : p1Conf3} {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)}
    {S : ScBanach} {a : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0} {w : S 0 → Fin 3 → ℂ}
    {s₀ : S 0} {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} {e f : p1Conf3} {K₀ : ℂ} {V : Set (S 0)}
    {P : S 0 → ℂ × P1tcW} {K : S 0 → ℂ} {X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0}
    (L : P1tc1Lift hA hD hB hDB hGC hσD hβ m c c' N₂ a x w s₀ x₀' e f K₀ V P K X) {s : S 0}
    (hs : s ∈ V) {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (H : P1tcNF β c (a s) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD (x s))) (w s) α)
    (H' : P1tcNF β c' (P s).1 (p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB (X s))) (m (K s)) α') :
    Nonempty (α.Iso α') := by
  refine p1tc1_iso_of_rel (e := p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
    (f := p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) H H' (L.zero_iff s hs) (L.marks s hs) (fun h => ?_)
    fun h => ⟨L.rel_ne s hs h, L.conj s hs h⟩
  have hP := (L.zero_iff s hs).1 h
  refine ⟨p1tt_cf_zero_at hP, ?_, L.rel_zero_main s hs h, L.rel_zero_ghost s hs h⟩
  change p1tcC (P s) (pt 2) = _
  rw [p1tcC, p1tc1_cg_eq]
  exact p1tt_cf_zero_at hP

end Lift

end GWMemoir
