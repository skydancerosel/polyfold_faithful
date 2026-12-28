import SFT.Compactness.FloorConst
import SFT.Compactness.InsertForms
import SFT.Compactness.SpecialPoints

/-!
# The marked points and the floors after a trivial cylinder is inserted

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  A sphere is attached to the limit surface at a special point `x`, at the depth `r_n` of the neck or of the punctured disc at `x`, on which the maps have the form of a trivial cylinder.  If `x` is a marked point, the point `0` of the sphere takes its place.  The proofs are ours.

* `eventually_attach_inl`: the points off the sphere are the old ones, for large `n`.
* **`eventually_floor_attach_inr`**: a function which is locally constant on the surfaces `Y_n`, for example the floor, has on the sphere the value of the component of `x`, for large `n`.
* **`MarkedDiscs.attach`**, **`MarkedFormsStd.attach`**: discs at the marked points and the forms of the maps there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Compactness SFT.Filler

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {N : ℕ} {Φ : Q → RN N} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S]

variable (D : GluedSeq Y) {x : D.X.S} {ψ : OpenPartialHomeomorph D.X.S ℂ} (l : SphereScale) (hx : AttachDisk D.𝒟 x ψ) (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
  (hr2 : ∀ n, r n < 1 / 2) (hc : ∀ n, l.1 * ‖parAt x (D.c n)‖ < r n) (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))

local notation "𝒢" => GluedSeq.attach D l hx hk r hr hr2 hc hr0 har

/-- The points of the surface which are not on the sphere. -/
theorem eventually_attach_inl {q : D.X.S} (hq : q ∉ nodalPts D.X) (hqx : q ≠ x) : ∀ᶠ n in atTop, (𝒢).toY n (Sum.inl q : D.X.S ⊕ S2) = D.toY n q := by
  have h1 : (Sum.inl q : D.X.S ⊕ S2) ∉ nodalPts (𝒢).X := fun h => by
    rcases (mem_nodalPts_attach x).1 h with h | h | ⟨q', hq', h⟩
    · exact hqx (Sum.inl_injective h)
    · exact Sum.inl_ne_inr h
    · by_cases h2 : q' = x
      · rw [h2, attachPt_self] at h; exact Sum.inl_ne_inr h
      · rw [attachPt_of_ne h2] at h; exact hq (Sum.inl_injective h ▸ hq')
  exact ((tendsto_id.prodMk (tendsto_const_nhds (x := (Sum.inl q : D.X.S ⊕ S2)))).eventually ((𝒢).eventually_mem_dom h1)).mono fun n hn => toY_attach_inl D l hx hk r hr hr2 hc hr0 har hn

/-- **The floor of the sphere** is the floor of the component of `x`. -/
theorem eventually_floor_attach_inr {F : ∀ n, (Y n).S → ℕ} (hF : ∀ n, IsLocallyConstant (F n)) {s : S2} (hs : (Sum.inr s : D.X.S ⊕ S2) ∉ nodalPts (GWMemoir.General.attach D.X x)) {q : D.X.S} (hq : q ∈ connectedComponent x) (hq' : q ∉ nodalPts D.X) :
    ∀ᶠ n in atTop, F n ((𝒢).toY n (Sum.inr s : D.X.S ⊕ S2)) = F n (D.toY n q) := by
  have hsi : s ≠ inftyS := fun h => hs ((mem_nodalPts_attach x).2 (Or.inr (Or.inl (congrArg Sum.inr h))))
  have hsx : x ∈ nodalPts D.X → zetaS s ≠ 0 := fun h h0 => hs ((mem_nodalPts_attach x).2 (Or.inr (Or.inr ⟨x, h, by
    rw [attachPt_self, zeroS, ← h0, zetaS.left_inv (mem_zetaS_source.2 hsi)]⟩)))
  -- a fixed point of the disc
  have hw₀ : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  obtain ⟨h1, -, h2⟩ := AttachDisk.symm_notMem hx (z := 1 / 2) (by rw [hw₀]; norm_num) (by norm_num)
  have h3 : ψ.symm (1 / 2) ∈ connectedComponent q := by rw [← connectedComponent_eq hq]; exact h2
  have e1 := D.eventually_floor_eq hF hq' h1 h3
  have e2 : ∀ᶠ n in atTop, (𝒢).toY n (Sum.inr s : D.X.S ⊕ S2) = D.toY n (ψ.symm (r n * zetaS s)) :=
    ((tendsto_id.prodMk (tendsto_const_nhds (x := (Sum.inr s : D.X.S ⊕ S2)))).eventually ((𝒢).eventually_mem_dom hs)).mono fun n hn => toY_attach_inr D l hx hk r hr hr2 hc hr0 har hn
  have e3 : ∀ᶠ n in atTop, ‖(r n * zetaS s : ℂ)‖ < 1 := by
    have h4 : Tendsto (fun n => r n * ‖zetaS s‖) atTop (𝓝 0) := by simpa using hr0.mul_const ‖zetaS s‖
    refine (h4.eventually (gt_mem_nhds one_pos)).mono fun n hn => ?_
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n)]
  have e4 : ∀ᶠ n in atTop, parAt x (D.c n) ≠ 0 → ‖parAt x (D.c n)‖ < ‖(r n * zetaS s : ℂ)‖ := by
    by_cases hxn : x ∈ nodalPts D.X
    · refine (har.eventually (gt_mem_nhds (norm_pos_iff.2 (hsx hxn)))).mono fun n hn _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr n), mul_comm]
      exact (div_lt_iff₀ (hr n)).1 hn
    · exact Eventually.of_forall fun n h => absurd (parAt_of_notMem hxn _) h
  have e5 : ∀ᶠ n in atTop, ‖parAt x (D.c n)‖ < 1 / 2 := by
    refine (hr0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun n hn => ?_
    nlinarith [hc n, l.2, norm_nonneg (parAt x (D.c n))]
  filter_upwards [e1, e2, e3, e4, e5] with n h4 h5 h6 h7 h8
  rw [h5, ← h4]
  -- the function is constant on the neck
  have hcont : ∀ w : ℂ, ‖w‖ < 1 → ‖parAt x (D.c n)‖ < ‖w‖ ∨ parAt x (D.c n) = 0 → ContinuousAt (fun w => F n (D.toY n (ψ.symm w))) w := fun w hw hw' =>
    (hF n).continuous.continuousAt.comp (ContinuousAt.comp (g := D.toY n) (f := ψ.symm) (continuousAt_toY D (hx.mem_dom hw hw')) (ψ.continuousAt_symm (hx.target (mem_closedBall_zero_iff.2 hw.le))))
  by_cases h0 : parAt x (D.c n) = 0
  · exact (convex_ball (0 : ℂ) 1).isPreconnected.constant (f := fun w => F n (D.toY n (ψ.symm w))) (fun w hw => (hcont w (mem_ball_zero_iff.1 hw) (Or.inr h0)).continuousWithinAt) (mem_ball_zero_iff.2 h6) (mem_ball_zero_iff.2 (by rw [hw₀]; norm_num))
  · exact (SmallDiskStructure.isPreconnected_annulus (norm_pos_iff.2 h0)).constant (f := fun w => F n (D.toY n (ψ.symm w))) (fun w hw => (hcont w hw.2 (Or.inl hw.1)).continuousWithinAt) ⟨h7 h0, h6⟩ ⟨by rw [hw₀]; exact h8, by rw [hw₀]; norm_num⟩

variable (x) in
open Classical in
/-- The discs at the marked points of the surface with an attached sphere. -/
def attachMarkedDisc (l : SphereScale) (χ : Fin M → OpenPartialHomeomorph D.X.S ℂ) (i : Fin M) : OpenPartialHomeomorph (GWMemoir.General.attach D.X x).S ℂ :=
  if D.X.marked i = x then (chartInr (scl l zetaS) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ) else (chartInl (χ i) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ)

/-- **Discs at the marked points after a sphere is attached**, if the other discs do not meet the disc at `x`. -/
theorem MarkedDiscs.attach {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} (h : MarkedDiscs D χ) (hdis : ∀ i, D.X.marked i ≠ x → Disjoint ((χ i).symm '' closedBall 0 1) (ψ.symm '' closedBall 0 1)) : MarkedDiscs (𝒢) (attachMarkedDisc D x l χ) := by
  have c1 : ∀ i, D.X.marked i = x → attachMarkedDisc D x l χ i = chartInr (scl l zetaS) := fun i hi => if_pos hi
  have c2 : ∀ i, D.X.marked i ≠ x → attachMarkedDisc D x l χ i = chartInl (χ i) := fun i hi => if_neg hi
  have m1 : ∀ i, D.X.marked i = x → (𝒢).X.marked i = Sum.inr zeroS := fun i hi => by
    change attachPt D.X x (D.X.marked i) = _; rw [hi, attachPt_self]
  have m2 : ∀ i, D.X.marked i ≠ x → (𝒢).X.marked i = Sum.inl (D.X.marked i) := fun i hi => attachPt_of_ne hi
  refine ⟨fun i => ?_, fun i i' hii => ?_, fun i n p hp => ?_⟩
  · by_cases hi : D.X.marked i = x
    · rw [c1 i hi, m1 i hi]; exact attachDisk_zero hx
    · rw [c2 i hi, m2 i hi]; exact attachDisk_inl hx hi (h.disc i) (hdis i hi)
  · by_cases hi : D.X.marked i = x
    · have hi' : D.X.marked i' ≠ x := fun h1 => hii (D.X.marked.injective (hi.trans h1.symm))
      rw [c1 i hi, c2 i' hi']
      refine disjoint_left.2 ?_
      rintro _ ⟨z, -, rfl⟩ ⟨w, -, hw⟩
      exact Sum.inl_ne_inr hw
    · rw [c2 i hi]
      by_cases hi' : D.X.marked i' = x
      · rw [c1 i' hi']
        refine disjoint_left.2 ?_
        rintro _ ⟨z, -, rfl⟩ ⟨w, -, hw⟩
        exact Sum.inr_ne_inl hw
      · rw [c2 i' hi']
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
        exact disjoint_left.1 (h.disjoint i i' hii) ⟨z, hz, rfl⟩ ⟨w, hw, Sum.inl_injective hwz⟩
  · by_cases hi : D.X.marked i = x
    · rw [c1 i hi] at hp
      obtain ⟨z, -, rfl⟩ := hp
      rfl
    · rw [c2 i hi] at hp
      obtain ⟨z, hz, rfl⟩ := hp
      exact h.struct i n _ ⟨z, hz, rfl⟩

variable {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {σ : ℕ → D.X.S → ℝ} {τ : ℕ → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {rate : EndKind H → ℝ} {P : orbits H} {b : Bool} {S C : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {cx mx : ℝ} {qx : Q}

open Classical in
/-- **The forms at the marked points after a sphere is attached** at `x`, for the shifts `τ_n = σ_n(x) ± T L(r_n)` of the sphere, where `L(r_n)` is its depth.  If `x` is a marked point, the constant there changes by the factor `l` of the coordinate. -/
theorem MarkedFormsStd.attach {χ : Fin M → OpenPartialHomeomorph D.X.S ℂ} {κm : Fin M → EndKind H} {cm mm : Fin M → ℝ} {qm : Fin M → Q} (hM : MarkedFormsStd D B Φ σ a₀ u₀ rate χ κm cm mm qm) (hD : MarkedDiscs (𝒢) (attachMarkedDisc D x l χ)) (hrate : ∀ κ, 0 < rate κ)
    (hX : SpecialForm D Φ (fun n => (B n).a) (fun n => (B n).u) σ a₀ u₀ x ψ (fun _ => ψ.symm) (some (P, b)) S C (rate (some (P, b))) c m q cx mx qx) (hX' : ∀ i, D.X.marked i = x → κm i = some (P, b) ∧ cm i = cx ∧ mm i = mx ∧ qm i = qx)
    (hτ : ∀ n, τ n = σ n x + EndKind.slope (some (P, b)) * neckLen (r n)) :
    MarkedFormsStd (𝒢) B Φ (fun n => (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ (cylA (some (P, b)) cx) : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ (cylU P b mx) : D.X.S ⊕ S2 → Q) rate (attachMarkedDisc D x l χ) κm
      (fun i => if D.X.marked i = x then cx + EndKind.slope (some (P, b)) * neckLen ((l.1 : ℂ)⁻¹) else cm i) mm qm := by
  refine ⟨fun i => ?_, hM.smooth, hM.punct⟩
  by_cases hi : D.X.marked i = x
  · obtain ⟨k1, k2, k3, k4⟩ := hX' i hi
    exact ⟨_, _, _, _, _, (SpecialForm.attach_zero D l hx hk r hr hr2 hc hr0 har hX (hrate _).le hτ).cast (by change attachPt D.X x (D.X.marked i) = _; rw [hi, attachPt_self]) (if_pos hi) k1 (by rw [k1]) (if_pos hi) k3 k4⟩
  · obtain ⟨S', C', c', m', q', h⟩ := hM.form i
    have h1 : AttachDisk (𝒢).𝒟 (Sum.inl (D.X.marked i) : D.X.S ⊕ S2) (chartInl (χ i)) := by
      have h2 := hD.disc i
      have h3 : (𝒢).X.marked i = Sum.inl (D.X.marked i) := attachPt_of_ne hi
      have h4 : attachMarkedDisc D x l χ i = chartInl (χ i) := if_neg hi
      rwa [h3, h4] at h2
    have h5 : ∀ n, parAt (X := (𝒢).X) (Sum.inl (D.X.marked i) : D.X.S ⊕ S2) ((𝒢).c n) = 0 := fun n => by
      have h6 := marked_not_mem_nodalPts (X := (𝒢).X) i
      have h3 : (𝒢).X.marked i = Sum.inl (D.X.marked i) := attachPt_of_ne hi
      rw [h3] at h6; exact parAt_of_notMem h6 _
    exact ⟨_, _, _, _, _, (SpecialForm.attach_old D l hx hk r hr hr2 hc hr0 har h1 h (hrate _).le (fun n h0 => absurd (parAt_of_notMem (marked_not_mem_nodalPts i) _) h0) (by simp only [h5, norm_zero]; exact tendsto_const_nhds)).cast (attachPt_of_ne hi) (if_neg hi) rfl rfl (if_neg hi) rfl rfl⟩

end SFT.Compactness
