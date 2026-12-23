import GWMemoir.P1Kk10
import GWMemoir.P1Hi16

/-!
# Charts over two tree charts with the same twist

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Theorem 1.8.
A nodal stable map of the class `[ℙ¹]` lies over the gluing parameter `0` in a chart over a tree
chart `C` and in a chart over a second tree chart `C'`, with the same twist, the same labelling, the
same moduli and the same section.  The radii of the two charts are independent of each other and
satisfy any two conditions which hold for all small radii: the radius of the charts at the centres
of the map with values in a compact set of triples is bounded below (`p1hi_ok_unif`), over `C` and
over `C'`, and the map has centres with values in one compact set and sections of arbitrarily small
norm.

* **`p1kk11_jointN`**: one node, the types `nod s`;
* **`p1kk11_jointT`**: the three marked points on the ghost;
* **`p1kk11_jointC`**: two nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open GWMemoir.Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-- A bound for the norm of `x` which keeps `x` and `S x` small. -/
lemma p1kk11_small {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : E →L[ℝ] F) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    ∃ ε > 0, ∀ x, ‖x‖ < ε → ‖x‖ < r ∧ ‖S x‖ < r' := by
  have hc : 0 < ‖S‖ + 1 := by positivity
  refine ⟨min r (r' / (‖S‖ + 1)), lt_min hr (div_pos hr' hc), fun x hx =>
    ⟨hx.trans_le (min_le_left _ _), ?_⟩⟩
  have h := (lt_div_iff₀ hc).1 (hx.trans_le (min_le_right _ _))
  have h2 := S.le_opNorm x
  nlinarith [norm_nonneg x]

/-! ## 1. One node, the types `nod s` -/

section N

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {A' : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA' : IsStdNeck A')
  {δ : ℕ → ℝ} (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hD' : P1NDense hA' δ h0 hmono)

/-- **The radius of the charts with a further condition is bounded below along the centres.** -/
theorem p1kk11_radN (hs0 : ∀ j, 1 ≤ A.s0 j) (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {w : S2}
    {u : C(twoSpheres.S, S2)} (hu : u ∈ p1hiGoodN (δ 0) w) {K : Set p1Conf3} (hK : IsCompact K)
    {Q : P1hfDat → Prop} (hQ : P1hiSmN hA δ h0 hmono hD Q) :
    ∃ ρ > 0, ∀ S : P1hdTw twoSpheres, (∀ z, S.c z ∈ K) →
      ∀ y : (p1NEuSc hA δ h0 hmono hD) 0, ‖y‖ < ρ → p1hfMap0 S (p1NEta hA δ h0 hmono hD y) = u →
        ∀ lab : Fin 3, ∃ D : P1hfDat, (P1hfOK hA δ h0 hmono hD D ∧ Q D) ∧ D.A = S ∧ D.lab = lab ∧
          ‖y‖ < D.r := by
  obtain ⟨hreg, -, hmain, hghost, ⟨c, hc, t, ht, hlow⟩, hv0, hv2, -⟩ := hu
  obtain ⟨r₁, hr₁, hQ⟩ := hQ
  obtain ⟨r₀, hr₀, hok⟩ := p1hi_ok_unif hA δ h0 hmono hD hs0 hδ0 hδ hreg hmain hghost hc ht hlow
    hv0 hv2 hK
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  refine ⟨min r₀ r₁, hr, fun S hS y hy he lab => ?_⟩
  obtain ⟨s₁, s₀, hs₀, hok⟩ := hok S hS y (hy.trans_le (min_le_left _ _)) he lab
  obtain ⟨s₂, hs₂, hq⟩ := hQ _ (hok _ s₀ hr hs₀ (min_le_left _ _) le_rfl) (min_le_right _ _)
  have hs : 0 < min s₀ s₂ := lt_min hs₀ hs₂
  exact ⟨_, ⟨hok (min r₀ r₁) (min s₀ s₂) hr hs (min_le_left _ _) (min_le_left _ _),
    hq (min s₀ s₂) hs (min_le_right _ _) (min_le_left _ _)⟩, rfl, rfl, hy⟩

/-- The point `(0, y)` of a chart of type `N`. -/
lemma p1kk11_memN (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ}
    (hβ : IsCutoff β) (D : P1hfDat) {y : (p1NEuSc hA δ h0 hmono hD) 0} (hy : ‖y‖ < D.r) :
    ((0, y) : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) ∈
      p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D :=
  ⟨(mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
    ⟨by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact saA1_pos hG,
      p1NProj_zero hA δ h0 hmono hD hG hσ hβ y, hy⟩,
    by change ‖(0 : ℂ)‖ < _; rw [norm_zero]; exact D.spos⟩

/-- **A stable map with one node lies in two charts with the same twist** over two atlases, with any
conditions which hold for all small radii. -/
theorem p1kk11_jointN (hG : GlueCharts A) (hG' : GlueCharts A') (hσ : P1NSigDisc A)
    (hσ' : P1NSigDisc A') (h1 : ∀ j, A.s0 j = 1) (h1' : ∀ j, A'.s0 j = 1) (hδ0 : 0 < δ 0)
    (hδ : ∀ m, δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {Q Q' : P1hfDat → Prop} (hQ : P1hiSmN hA δ h0 hmono hD Q)
    (hQ' : P1hiSmN hA' δ h0 hmono hD' Q') {α : StableMap omS2 3 3 (δ 0)} {s : Fin 3}
    (hα : P1hcForm (.nod s) α) :
    ∃ (D D' : P1hfDat) (h : P1hfOK hA δ h0 hmono hD D) (h' : P1hfOK hA' δ h0 hmono hD' D')
      (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D)
      (x' : p1hfO hA' δ h0 hmono hD' hG' hσ' hδ0 hβ D'), Q D ∧ Q' D' ∧ D'.A = D.A ∧
        D'.lab = D.lab ∧ x.1.1 = 0 ∧ x'.1.1 = 0 ∧
        p1NEta hA' δ h0 hmono hD' x'.1.2 = p1NEta hA δ h0 hmono hD x.1.2 ∧
        Nonempty (α.Iso (p1hfObj h x)) ∧ Nonempty (α.Iso (p1hfObj h' x')) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hgh : p1soK (p1NDom0 s) (Sum.inr (pt 0) : S22) ≠ p1soK (p1NDom0 s) (Sum.inl (pt 2) : S22) :=
    fun e => by
      have h1 := p1soK_eq'.1 e
      have h2 : (Sum.inr (pt 0) : S22) ∈ connectedComponent (Sum.inl (pt 2) : S22) :=
        h1 ▸ mem_connectedComponent
      rw [connectedComponent_inl] at h2
      obtain ⟨z, hz⟩ := h2
      exact absurd hz (by simp)
  obtain ⟨w, -, u, hu, f, hf⟩ := p1hi_norm_nod hδ0 (hδ 0).le dense_univ s U.reg
    (U.matching _ _ rfl)
    ((p1so_area_congr_comp (X := p1NDom0 s) (p1hf_inl_comp _ _)).trans U.main) (U.ghost _ hgh)
  obtain ⟨B, x, hB⟩ := p1hi_exists_twist_two hA δ h0 hmono hD hG hδ0 (hδ 0) hu.1 hu.2.1 hu.2.2.1
    hu.2.2.2.1
  obtain ⟨K, hK, H⟩ := p1hi_recentre_two hA hG δ h0 hmono hD hσ B x
  obtain ⟨S, hS⟩ := p1kk_exists_one hA hA' h0 hmono hD hD' hG hG' h1 h1' hδ0 hδ hW
  obtain ⟨ρ, hρ, k⟩ := p1kk11_radN hA h0 hmono hD (fun j => (h1 j).ge) hδ0 (hδ 0) hu hK hQ
  obtain ⟨ρ', hρ', k'⟩ := p1kk11_radN hA' h0 hmono hD' (fun j => (h1' j).ge) hδ0 (hδ 0) hu hK hQ'
  obtain ⟨ε, hε, hs⟩ := p1kk11_small (S 0) hρ hρ'
  obtain ⟨T, y, hy, hT, he⟩ := H ε hε
  obtain ⟨hy1, hy2⟩ := hs y hy
  have e1 : p1hfMap0 T (p1NEta hA δ h0 hmono hD y) = u := he.trans hB
  have e2 : p1hfMap0 T (p1NEta hA' δ h0 hmono hD' (S 0 y)) = u := by rw [hS]; exact e1
  obtain ⟨D, ⟨hO, hq⟩, d1, d2, d3⟩ := k T hT y hy1 e1 s
  obtain ⟨D', ⟨hO', hq'⟩, d1', d2', d3'⟩ := k' T hT (S 0 y) hy2 e2 s
  have hx := p1kk11_memN hA h0 hmono hD hG hσ hδ0 hβ D d3
  have hx' := p1kk11_memN hA' h0 hmono hD' hG' hσ' hδ0 hβ D' d3'
  refine ⟨D, D', hO, hO', ⟨_, hx⟩, ⟨_, hx'⟩, hq, hq', d1'.trans d1.symm, d2'.trans d2.symm, rfl,
    rfl, hS y, ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := p1hfObj_zero_dom_u hO ⟨_, hx⟩ rfl
    obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl (g1.trans (congrArg p1NDom0 d2)) g2 f
      fun z => by rw [d1]; exact (congrFun e1 z).trans (hf z)
    exact ⟨F.trans G⟩
  · obtain ⟨g1, g2⟩ := p1hfObj_zero_dom_u hO' ⟨_, hx'⟩ rfl
    obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl (g1.trans (congrArg p1NDom0 d2')) g2 f
      fun z => by rw [d1']; exact (congrFun e2 z).trans (hf z)
    exact ⟨F.trans G⟩

end N

/-! ## 2. The three marked points on the ghost -/

section T

variable {C C₀ : NTChart sphTree2 ntCentre2}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀

lemma p1kk11_mapT (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (S : P1hdTw sphTree2.X)
    (y : (ntEuSc C) 0) : p1hfMap0 (p1hgOfTree S)
      (p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nbIncl C hle y)) =
        S.act fun z => p1NLoc.ex ⟨ntCentre2.fold z, ntocEta C y z⟩ := by
  rw [p1hi_eta_tree2, ntCentre2_fold]; rfl

/-- **The radius of the charts at a triple point with a further condition is bounded below along the
centres.** -/
theorem p1kk11_radT (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C) (hE : P1TripObjE0 C)
    (h1 : ∀ j, (ntA2 C).s0 j = 1) {w₀ w₁ : S2} {u : C(twoSpheres.S, S2)}
    (hu : u ∈ p1hiGoodT (C.δ 0) w₀ w₁) {K : Set p1Conf3} (hK : IsCompact K) {Q : P1hgDat → Prop}
    (hQ : P1hiSmT C Q) : ∃ ρ > 0, ∃ t₁ > 0, ∀ S : P1hdTw sphTree2.X, (∀ z, S.c z ∈ K) →
      ∀ y : (ntEuSc C) 0, ‖y‖ < ρ →
        S.act (fun z => p1NLoc.ex ⟨ntCentre2.fold z, ntocEta C y z⟩) = u →
          ∀ {l κ₀ : ℂ} {t : ℝ}, 0 < t → t ≤ t₁ → (∀ k ∈ closedBall κ₀ t, P1TripLam l k) →
            ∃ D : P1hgDat, (P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D ∧ Q D) ∧
              D.A = p1hgOfTree S ∧ D.l = l ∧ D.κ₀ = κ₀ ∧ ‖y‖ < D.r := by
  obtain ⟨hreg, -, hmain, hghost, hl0, hl1, -⟩ := hu
  obtain ⟨r₁, hr₁, t₁, ht₁, hQ⟩ := hQ
  obtain ⟨r₀, hr₀, hok⟩ := p1hi_ok_unifT (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (fun j => (h1 j).ge) C.hδ0 (C.hδ 0) hreg hmain hghost hl0 hl1 hK
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  refine ⟨min r₀ r₁, hr, t₁, ht₁, fun S hS y hy he l κ₀ t ht htt hlam => ?_⟩
  obtain ⟨s₁, s₀, hs₀, hok⟩ := hok (p1hgOfTree S) hS (p1nbIncl C hle y)
    ((p1nb_norm_incl C hle y).le.trans_lt (hy.trans_le (min_le_left _ _)))
    (p1to_eta_zero C hle hE y) ((p1kk11_mapT C hle S y).trans he) ht hlam
  obtain ⟨s₂, hs₂, hq⟩ := hQ _ (hok _ s₀ hr hs₀ (min_le_left _ _) le_rfl) (min_le_right _ _) htt
  have hs : 0 < min s₀ s₂ := lt_min hs₀ hs₂
  exact ⟨_, ⟨hok (min r₀ r₁) (min s₀ s₂) hr hs (min_le_left _ _) (min_le_left _ _),
    hq (min s₀ s₂) hs (min_le_right _ _) (min_le_left _ _)⟩, rfl, rfl, rfl, hy⟩

/-- **A stable map with a triple point lies in two charts with the same twist** over two tree
charts, with any conditions which hold for all small radii. -/
theorem p1kk11_jointT (hle : P1NBLe C) (hE : P1TripObjE0 C) (hσ : ∃ e : C.s = 2, C.σ = p1trcSig ∘
      Fin.cast e) (h1 : ∀ j, (ntA2 C).s0 j = 1) (hle' : P1NBLe C') (hE' : P1TripObjE0 C')
    (hEc' : P1TripEc C') (h1' : ∀ j, (ntA2 C').s0 j = 1) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
    {β : ℝ → ℝ} (hβ : IsCutoff β) {Q Q' : P1hgDat → Prop} (hQ : P1hiSmT C Q) (hQ' : P1hiSmT C' Q')
    {α : StableMap omS2 3 3 (C.δ 0)} (hα : P1hcForm .trip α) :
    ∃ (D D' : P1hgDat) (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)
      (h' : P1hgOK (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') D') (x : p1hgO C hβ D)
      (x' : p1hgO C' hβ D'), Q D ∧ Q' D' ∧ D'.A = D.A ∧ D'.l = D.l ∧ D'.κ₀ = D.κ₀ ∧
        x.1.1 = 0 ∧ x'.1.1 = 0 ∧ ntKEta C' x'.1.2 = ntKEta C x.1.2 ∧
        Nonempty (α.Iso (p1hgObj h (p1hgParC hle hE x))) ∧
        Nonempty (α.Iso (p1hgObj h' (p1hgParC hle' hE' x'))) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd with
  | trip l κ hl =>
  have hgh : p1soK (p1TripDom0F l κ hl) (Sum.inr (pt 0) : S22) ≠
      p1soK (p1TripDom0F l κ hl) (Sum.inl (pt 2) : S22) := fun e => by
    have h1 := p1soK_eq'.1 e
    have h2 : (Sum.inr (pt 0) : S22) ∈ connectedComponent (Sum.inl (pt 2) : S22) :=
      h1 ▸ mem_connectedComponent
    rw [connectedComponent_inl] at h2
    obtain ⟨z, hz⟩ := h2
    exact absurd hz (by simp)
  obtain ⟨w₀, -, w₁, -, u, hu, f, hf⟩ := p1hi_norm_trip C.hδ0 (C.hδ 0).le dense_univ hl hl U.reg
    (U.matching _ _ rfl)
    ((p1so_area_congr_comp (X := p1TripDom0F l κ hl) (p1hf_inl_comp _ _)).trans U.main)
    (U.ghost _ hgh)
  have hmX : ∀ x y, s(x, y) ∈ sphTree2.X.nodes → u x = u y := by
    intro x y hxy
    rw [p1nb_nodes] at hxy
    have h' : s((x : S22), y) = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hxy
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu.2.1
    · exact hu.2.1.symm
  obtain ⟨K, hK, H⟩ := p1hi_centres_of C ntocStd_ntCentre2 (p1hi_reg_tree2 hu.1) hmX
    (p1hi_appr_two C hσ hu.1 C.hδ0 (C.hδ 0).le hu.2.1 hu.2.2.1 hu.2.2.2.1)
  obtain ⟨S, hS⟩ := p1kk_exists_T (C := C) (C₀ := C₀) hle hE h1 hle' hEc' h1' hW
  have hSk : ∀ x, ntKEta C' (S 0 x) = ntKEta C x := fun x =>
    (p1kk9_keta C' hle' _).trans ((hS x).trans (p1kk9_keta C hle x).symm)
  obtain ⟨ρ, hρ, t₁, ht₁, k⟩ := p1kk11_radT C hle hE h1 hu hK hQ
  obtain ⟨ρ', hρ', t₁', ht₁', k'⟩ := p1kk11_radT C' hle' hE' h1' hu hK hQ'
  obtain ⟨ε, hε, hs⟩ := p1kk11_small (S 0) hρ hρ'
  obtain ⟨T, y, hy, hT, he⟩ := H ε hε
  obtain ⟨hy1, hy2⟩ := hs y hy
  have e2 : T.act (fun z => p1NLoc.ex ⟨ntCentre2.fold z, ntocEta C' (S 0 y) z⟩) = u := by
    have hy : ntocEta C' (S 0 y) = ntocEta C y :=
      (ntKEta_eq C' (ntocEta_spec C' _).1 (ntocEta_spec C' _).2.2.1).symm.trans
        ((hSk y).trans (ntKEta_eq C (ntocEta_spec C y).1 (ntocEta_spec C y).2.2.1))
    rw [hy]; exact he
  obtain ⟨t, ht, hlam⟩ := p1hg_exists_disc hl
  have ht0 : 0 < min t (min t₁ t₁') := lt_min ht (lt_min ht₁ ht₁')
  have hlam' : ∀ k ∈ closedBall κ (min t (min t₁ t₁')), P1TripLam l k := fun k hk =>
    hlam k (closedBall_subset_closedBall (min_le_left _ _) hk)
  obtain ⟨D, ⟨hO, hq⟩, d1, d2, d3, d4⟩ := k T hT y hy1 he ht0
    ((min_le_right _ _).trans (min_le_left _ _)) hlam'
  obtain ⟨D', ⟨hO', hq'⟩, d1', d2', d3', d4'⟩ := k' T hT (S 0 y) hy2 e2 ht0
    ((min_le_right _ _).trans (min_le_right _ _)) hlam'
  have hx := p1hi_memT hβ D d4
  have hx' := p1hi_memT hβ D' d4'
  have key : ∀ (m m' q q' : ℂ) (_ : m = m') (_ : q = q') h1 h2,
      p1TripDom0F m q h1 = p1TripDom0F m' q' h2 := by
    rintro m _ q _ rfl rfl _ _; rfl
  refine ⟨D, D', hO, hO', ⟨_, hx⟩, ⟨_, hx'⟩, hq, hq', d1'.trans d1.symm, d2'.trans d2.symm,
    d3'.trans d3.symm, rfl, rfl, hSk y, ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := p1hgObj_zero_dom_u hO (p1hgParC hle hE ⟨_, hx⟩) rfl
    obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl
      (g1.trans (key _ _ _ _ d2 ((add_zero D.κ₀).trans d3) _ hl)) g2 f fun z => by
        rw [d1]
        exact (congrFun ((p1kk11_mapT C hle T y).trans he) z).trans (hf z)
    exact ⟨F.trans G⟩
  · obtain ⟨g1, g2⟩ := p1hgObj_zero_dom_u hO' (p1hgParC hle' hE' ⟨_, hx'⟩) rfl
    obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl
      (g1.trans (key _ _ _ _ d2' ((add_zero D'.κ₀).trans d3') _ hl)) g2 f fun z => by
        rw [d1']
        exact (congrFun ((p1kk11_mapT C' hle' T (S 0 y)).trans e2) z).trans (hf z)
    exact ⟨F.trans G⟩

end T

/-! ## 3. Two nodes -/

section C3

variable {C C₀ : NTChart chain3 ntCentre3}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀

/-- **The radius of the charts on the chain with a further condition is bounded below along the
centres.** -/
theorem p1kk11_radC (C : NTChart chain3 ntCentre3) (hL : C.L = p1NLoc)
    (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {w₀ w₁ : S2} {u : C(chain3.X.S, S2)}
    (hu : u ∈ p1hiGoodC (C.δ 0) w₀ w₁) {K : Set p1Conf3} (hK : IsCompact K) {Q : P1hhDat → Prop}
    (hQ : P1hiSmC C Q) : ∃ ρ > 0, ∀ S : P1hdTw chain3.X, (∀ z, S.c z ∈ K) →
      ∀ y : (ntEuSc C) 0, ‖y‖ < ρ → S.act (p1hhU C y) = u → ∀ lab : Equiv.Perm (Fin 3),
        ∃ D : P1hhDat, (P1hhOK C D ∧ Q D) ∧ D.A = S ∧ D.lab = lab ∧ ‖y‖ < D.r := by
  obtain ⟨hreg, -, hA0, hA1, hA2, hl0, hl1, hval, -⟩ := hu
  have hst : P1csgStab C := by obtain ⟨e, hσ⟩ := hσ; exact p1corner_stab e hσ
  obtain ⟨r₁, hr₁, hQ⟩ := hQ
  obtain ⟨r₀, hr₀, hok⟩ := p1hi_ok_unifC C hL hst hreg hA0 hA1 hA2 hl0 hl1 hval hK
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  refine ⟨min r₀ r₁, hr, fun S hS y hy he lab => ?_⟩
  obtain ⟨s₁, s₀, hs₀, hok⟩ := hok S hS y (hy.trans_le (min_le_left _ _)) he lab
  obtain ⟨s₂, hs₂, hq⟩ := hQ _ (hok _ s₀ hr hs₀ (min_le_left _ _) le_rfl) (min_le_right _ _)
  have hs : 0 < min s₀ s₂ := lt_min hs₀ hs₂
  exact ⟨_, ⟨hok (min r₀ r₁) (min s₀ s₂) hr hs (min_le_left _ _) (min_le_left _ _),
    hq (min s₀ s₂) hs (min_le_right _ _) (min_le_left _ _)⟩, rfl, rfl, hy⟩

/-- **A stable map on the chain lies in two charts with the same twist** over two tree charts, with
any conditions which hold for all small radii. -/
theorem p1kk11_jointC (hL : C.L = p1NLoc) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (h1 : ∀ j, C.A.s0 j = 1) (hL' : (C').L = p1NLoc)
    (hσ' : ∃ e : (C').s = 2, (C').σ = ntSig3 ∘ Fin.cast e) (h1' : ∀ j, (C').A.s0 j = 1)
    {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β) {Q Q' : P1hhDat → Prop}
    (hQ : P1hiSmC C Q) (hQ' : P1hiSmC C' Q') {α : StableMap omS2 3 3 (C.δ 0)} {m : Fin 3}
    (hα : P1hcForm (.chain m) α) :
    ∃ (D D' : P1hhDat) (h : P1hhOK C D) (h' : P1hhOK C' D') (x : p1hhO C hβ D)
      (x' : p1hhO C' hβ D'), Q D ∧ Q' D' ∧ D'.A = D.A ∧ D'.lab = D.lab ∧ D.lab = p1cdTau m ∧
        x.1.1 = 0 ∧ x'.1.1 = 0 ∧ ntocEta C' x'.1.2 = ntocEta C x.1.2 ∧
        Nonempty (α.Iso (p1hhObj h x)) ∧ Nonempty (α.Iso (p1hhObj (C := C') h' x')) := by
  obtain ⟨D₀, x₀, hd, U, ⟨F⟩⟩ := hα
  cases hd
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 →
      (chain3Dom (p1cdTau m)).area omS2 U.u (NTSph.comp chain3.k v (pt 0)) = 0 := fun v hv =>
    U.ghost _ fun e => by
      have h1 := p1soK_eq'.1 e
      have h2 : NTSph.comp chain3.k v (pt 0) ∈ connectedComponent (NTSph.comp chain3.k 0 (pt 2)) :=
        h1 ▸ mem_connectedComponent
      rw [ntoc_connectedComponent_eq (T := chain3)] at h2
      obtain ⟨z, hz⟩ := h2
      have h3 := congrArg (fun y => (NTSph.proj chain3.k y).1) hz
      have h4 : (0 : Fin (chain3.k + 1)) = v :=
        (congrArg Prod.fst (NTSph.proj_comp chain3.k 0 z)).symm.trans
          (h3.trans (congrArg Prod.fst (NTSph.proj_comp chain3.k v (pt 0))))
      exact hv h4.symm
  obtain ⟨w₀, -, w₁, -, u, hu, f, hf⟩ := p1hi_norm_chain C.hδ0 (C.hδ 0).le dense_univ (p1cdTau m)
    U.reg U.matching ((p1so_area_congr_comp (X := chain3Dom (p1cdTau m))
      (p1hh_comp_congr 0 _ _)).trans U.main) (hgh 1 (by decide)) (hgh 2 (by decide))
  obtain ⟨K, hK, H⟩ := p1hi_centres_of C ntocStd_ntCentre3 hu.1 hu.2.1
    (p1hi_appr_chain C hσ hu.1 C.hδ0 (C.hδ 0).le hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1)
  obtain ⟨S, hS⟩ := p1kk_exists_C (C := C) (C₀ := C₀) h1 hσ h1' hσ' hW
  obtain ⟨ρ, hρ, k⟩ := p1kk11_radC C hL hσ hu hK hQ
  obtain ⟨ρ', hρ', k'⟩ := p1kk11_radC C' hL' hσ' hu hK hQ'
  obtain ⟨ε, hε, hs⟩ := p1kk11_small (S 0) hρ hρ'
  obtain ⟨T, y, hy, hT, he⟩ := H ε hε
  obtain ⟨hy1, hy2⟩ := hs y hy
  have e1 : T.act (p1hhU C y) = u := by
    rw [← he]; unfold p1hhU; rw [hL]; rfl
  have e2 : T.act (p1hhU C' (S 0 y)) = u := by
    rw [← e1]; unfold p1hhU; rw [hS, hL, hL']
  obtain ⟨D, ⟨hO, hq⟩, d1, d2, d3⟩ := k T hT y hy1 e1 (p1cdTau m)
  obtain ⟨D', ⟨hO', hq'⟩, d1', d2', d3'⟩ := k' T hT (S 0 y) hy2 e2 (p1cdTau m)
  have hx := p1hi_memC hβ D d3
  have hx' := p1hi_memC hβ D' d3'
  refine ⟨D, D', hO, hO', ⟨_, hx⟩, ⟨_, hx'⟩, hq, hq', d1'.trans d1.symm, d2'.trans d2.symm, d2, rfl,
    rfl, hS y, ?_, ?_⟩
  · obtain ⟨g1, g2⟩ := p1hhObj_dom_u_00 hO ⟨_, hx⟩ rfl rfl
    obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl (g1.trans (congrArg chain3Dom d2)) g2 f
      fun z => by rw [d1]; exact (congrFun e1 z).trans (hf z)
    exact ⟨F.trans G⟩
  · obtain ⟨g1, g2⟩ := p1hhObj_dom_u_00 hO' ⟨_, hx'⟩ rfl rfl
    obtain ⟨G⟩ := p1hi_iso_of (γ := U.toMap _) rfl HEq.rfl (g1.trans (congrArg chain3Dom d2')) g2 f
      fun z => by rw [d1']; exact (congrFun e2 z).trans (hf z)
    exact ⟨F.trans G⟩

end C3

end GWMemoir
