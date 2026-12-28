import SFT.Compactness.OffPoints
import SFT.Compactness.GluedPubForms

/-!
# Locally constant functions on glued surfaces

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  Let `Y_n` be glued surfaces of the noded surface `X`, and let `F_n` be locally constant functions on `Y_n`, for example the floors of buildings.  The proofs are ours.

* **`GluedSeq.eventually_floor_eq`**: at two points of one component of `X` the values are equal for large `n`.
* **`GluedSeq.exists_floor_dom`**: if `F_n` has the values `0, …, t_n`, then for a subsequence the values do not depend on `n`.  No bound for `t_n` is needed: it is less than the number of the components of `X`.
* `GluedSeq.exists_near_node`, `GluedSeq.exists_on_neck`: points near a nodal point which is not resolved, and on a neck.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General GWMemoir.General.SmallDiskStructure

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M}

/-- **At two points of one component of `X` the values are equal for large `n`.** -/
theorem _root_.GWMemoir.General.GluedSeq.eventually_floor_eq (D : GluedSeq Y) {F : ∀ n, (Y n).S → ℕ} (hF : ∀ n, IsLocallyConstant (F n)) {q q' : D.X.S} (hq : q ∉ nodalPts D.X) (hq' : q' ∉ nodalPts D.X) (h : q' ∈ connectedComponent q) :
    ∀ᶠ n in atTop, F n (D.toY n q') = F n (D.toY n q) := by
  classical
  by_contra h1
  obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 h1)
  let G : ∀ n, (Y (φ n)).S → ℕ := fun n y => if F (φ n) y = F (φ n) (D.toY (φ n) q) then 0 else 1
  obtain ⟨κ, -, fl, h3, h4⟩ := (D.comp hφ).exists_floor (F := G) (fun n => (hF (φ n)).comp fun i => if i = F (φ n) (D.toY (φ n) q) then 0 else 1) (N := 1) fun n y => by dsimp only [G]; split_ifs <;> omega
  have h5 : ∀ p ∉ nodalPts D.X, ∀ᶠ n in atTop, G (κ n) (D.toY (φ (κ n)) p) = fl p := fun p hp => (tendsto_id.prodMk (tendsto_const_nhds (x := p))).eventually (h4 p hp)
  obtain ⟨n, h6, h7⟩ := ((h5 q hq).and (h5 q' hq')).exists
  have h8 : fl q' = fl q := h3.apply_eq_of_isPreconnected isPreconnected_connectedComponent h mem_connectedComponent
  rw [h8, ← h6] at h7
  simp only [G, if_true] at h7
  exact h2 (κ n) (by by_contra h9; rw [if_neg h9] at h7; exact one_ne_zero h7)

/-- **The values for a subsequence.**  Let the values of `F_n` be `0, …, t_n`.  Then for a subsequence `F_n` is given by one function on `X`, on the whole part of `X` which is glued, off the nodal points. -/
theorem _root_.GWMemoir.General.GluedSeq.exists_floor_dom (D : GluedSeq Y) {F : ∀ n, (Y n).S → ℕ} (hF : ∀ n, IsLocallyConstant (F n)) {t : ℕ → ℕ} (ht : ∀ n y, F n y ≤ t n) (ht' : ∀ n, ∀ i ≤ t n, ∃ y, F n y = i) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ fl : D.X.S → ℕ, IsLocallyConstant fl ∧ ∀ᶠ n in atTop, ∀ q ∈ D.𝒟.dom (D.c (κ n)), q ∉ nodalPts D.X → F (κ n) (D.toY (κ n) q) = fl q := by
  classical
  have hfin : Finite (ConnectedComponents D.X.S) := finite_components (S := (NodedSurface.ofNodal D.X).S)
  set K := Nat.card (ConnectedComponents D.X.S) with hK
  have hG : ∀ n, IsLocallyConstant fun y => min (F n y) K := fun n => (hF n).comp fun i => min i K
  obtain ⟨κ, hκ, fl, h1, h2⟩ := D.exists_floor hG (N := K) fun n y => min_le_right _ _
  have h3 := eventually_floor (D.comp hκ) (fl := fun n y => min (F (κ n) y) K) (lev := fl) (g := id) (fun n => hG (κ n)) h1 fun x hx => (tendsto_id.prodMk (tendsto_const_nhds (x := x))).eventually (h2 x hx)
  refine ⟨κ, hκ, fl, h1, h3.mono fun n hn => ?_⟩
  have hn' : ∀ q ∈ D.𝒟.dom (D.c (κ n)), q ∉ nodalPts D.X → min (F (κ n) (D.toY (κ n) q)) K = fl q := hn
  -- the values are less than the number of the components
  have h4 : t (κ n) < K := by
    by_contra h5
    have h6 : ∀ i : Fin (K + 1), ∃ q, fl q = i := fun i => by
      obtain ⟨y, hy⟩ := ht' (κ n) i ((Nat.lt_succ_iff.1 i.2).trans (not_lt.1 h5))
      obtain ⟨y', hy', hs⟩ := exists_notMem_special (Y (κ n)) y
      obtain ⟨q, hq, rfl⟩ := GluedPresentation.exists_toY D.presentation (κ n) y'
      have h7 : q ∉ nodalPts D.X := fun h => hs (Or.inr ((GluedPresentation.toY_mem_nodalPts_iff (P := D.presentation) hq).2 h))
      refine ⟨q, (hn' q hq h7).symm.trans ?_⟩
      change min (F (κ n) (D.presentation.toY (κ n) q)) K = _
      rw [(hF (κ n)).apply_eq_of_isPreconnected isPreconnected_connectedComponent hy' mem_connectedComponent, hy]
      exact min_eq_left (Nat.lt_succ_iff.1 i.2)
    choose q hq using h6
    have h8 : Injective fun i => ConnectedComponents.mk (q i) := fun i j hij => by
      have h9 : q i ∈ connectedComponent (q j) := by rw [← ConnectedComponents.coe_eq_coe.1 hij]; exact mem_connectedComponent
      have h10 := h1.apply_eq_of_isPreconnected isPreconnected_connectedComponent h9 mem_connectedComponent
      rw [hq, hq] at h10; exact Fin.ext h10
    have h11 := Nat.card_le_card_of_injective _ h8
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← hK] at h11
    omega
  intro q hq hq'
  rw [← hn' q hq hq']; exact (min_eq_left ((ht _ _).trans h4.le)).symm

/-- **A point near a nodal point which is not resolved.** -/
theorem _root_.GWMemoir.General.GluedSeq.exists_near_node (D : GluedSeq Y) {n : ℕ} {y : nodalPts D.X} (hc : (D.c n).at' y = 0) :
    ∃ q ∉ nodalPts D.X, q ∈ D.𝒟.dom (D.c n) ∧ q ∈ connectedComponent y.1 ∧ D.toY n q ∈ connectedComponent (D.toY n y.1) := by
  have : LocallyConnectedSpace D.X.S := ChartedSpace.locallyConnectedSpace E2 D.X.S
  have : LocallyConnectedSpace (Y n).S := ChartedSpace.locallyConnectedSpace E2 (Y n).S
  have := neBot_punctured (X := D.X) y.1
  have hy : y.1 ∈ D.𝒟.dom (D.c n) := (nodal_mem_dom_iff y).2 hc
  have h1 : ∀ᶠ q in 𝓝 y.1, q ∈ D.𝒟.dom (D.c n) ∧ q ∈ connectedComponent y.1 ∧ D.toY n q ∈ connectedComponent (D.toY n y.1) :=
    inter_mem (isOpen_dom.mem_nhds hy) (inter_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent) ((continuousAt_toY D hy).preimage_mem_nhds (isOpen_connectedComponent.mem_nhds mem_connectedComponent)))
  have h2 : ∀ᶠ q in 𝓝[≠] y.1, q ∉ nodalPts D.X := PlumbConv.eventually_notMem_ne (finite_nodalPts D.X) _
  obtain ⟨q, h3, h4⟩ := (h2.and (nhdsWithin_le_nhds h1)).exists
  exact ⟨q, h3, h4⟩

/-- **A point on a neck** comes from both sides. -/
theorem _root_.GWMemoir.General.GluedSeq.exists_on_neck (D : GluedSeq Y) {n : ℕ} {y : nodalPts D.X} (hc : (D.c n).at' y ≠ 0) :
    ∃ q ∉ nodalPts D.X, ∃ q' ∉ nodalPts D.X, q ∈ D.𝒟.dom (D.c n) ∧ q' ∈ D.𝒟.dom (D.c n) ∧ q ∈ connectedComponent y.1 ∧ q' ∈ connectedComponent (partner y).1 ∧ D.toY n q = D.toY n q' := by
  set c := (D.c n).at' y with hcd
  have h0 : 0 < √‖c‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hc)
  have h1 : √‖c‖ < 1 := by rw [Real.sqrt_lt' one_pos, one_pow]; exact (D.c n).norm_lt y
  -- a point of norm `√|c|` in the disc at `x`
  have key : ∀ (x : nodalPts D.X) (w : ℂ), ‖(D.c n).at' x‖ = ‖c‖ → ‖w‖ = √‖c‖ → D.𝒟.pt x w ∉ nodalPts D.X ∧ D.𝒟.pt x w ∈ D.𝒟.dom (D.c n) ∧ D.𝒟.pt x w ∈ connectedComponent x.1 ∧ D.𝒟.pt x w ∈ D.𝒟.disk x 1 ∧ D.𝒟.chart x (D.𝒟.pt x w) = w := fun x w hx hw => by
    have hw1 : ‖w‖ < 1 := hw ▸ h1
    have h2 : D.𝒟.chart x (D.𝒟.pt x w) = w := chart_pt hw1.le
    have h3 := pt_mem_cdisk (𝒟 := D.𝒟) (x := x) hw1.le hw1.le
    refine ⟨pt_notMem_nodalPts hw1.le (norm_pos_iff.1 (hw ▸ h0)), mem_dom_half fun z hz => ?_, ?_, ⟨h3.1, by rw [h2]; exact hw1⟩, h2⟩
    · rw [← eq_of_mem h3 hz, h2, hx, hw]
    · have h4 : IsPreconnected (D.𝒟.pt x '' ball 0 1) := isPreconnected_image_pt (convex_ball 0 1).isPreconnected ball_subset_closedBall
      have h5 : D.𝒟.pt x 0 = x.1 := by
        have h6 := D.𝒟.isHolChart x
        change (D.𝒟.chart x).symm 0 = x.1
        rw [← h6.2.1]; exact (D.𝒟.chart x).left_inv h6.1
      exact h4.subset_connectedComponent ⟨0, mem_ball_self one_pos, h5⟩ ⟨w, mem_ball_zero_iff.2 hw1, rfl⟩
  have hw : ‖((√‖c‖ : ℝ) : ℂ)‖ = √‖c‖ := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hw' : ‖c / ((√‖c‖ : ℝ) : ℂ)‖ = √‖c‖ := by rw [norm_div, hw]; exact Real.div_sqrt
  obtain ⟨a1, a2, a3, a4, a5⟩ := key y _ rfl hw
  obtain ⟨b1, b2, b3, b4, b5⟩ := key (partner y) _ (by rw [(D.c n).at_partner]) hw'
  refine ⟨_, a1, _, b1, a2, b2, a3, b3, (GlueOne.toZ_eq_iff (G := plainOne D n) a2 b2).2 (Or.inr ⟨y, hc, a4, b4, ?_⟩)⟩
  change D.𝒟.chart y _ * D.𝒟.chart (partner y) _ = c
  rw [a5, b5]; exact mul_div_cancel₀ _ (by exact_mod_cast h0.ne')

end SFT.Compactness
