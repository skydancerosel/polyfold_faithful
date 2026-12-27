import SFT.Building.StraightenSplitCylData
import SFT.Perturbation.DiscFamilyScale

/-!
# The trivial cylinders in coordinates with the germs of the cylinder coordinate

Sources: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3, 8 and 13; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.

* `eventually_small`: for a family of coordinates with the germs `ζ exp G(w, ζ)` the discs `{|g(ζ)| < ρ}` are small, uniformly in `w` and in the coordinates.
* **`isCyl_of_germ`**: let `φ`, `φ' = 1/φ` be the coordinates of a trivial cylinder for a complex structure `k`. If the coordinates `h_x = g_x(z_x)` at its punctures agree with `φ'`, `φ` where `|h_x| < ρ`, then the cylinder has the form `IsCyl` in the discs `{|h_x| < ρ}`, with maps which are holomorphic for `k`. The discs of the building need not be linear, and `k` need not be the structure of the surface.
* **`exists_cylHypFree`**: the trivial cylinders of a building as data for `exists_partGluing`, for all discs in which they have the form `IsCyl`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

/-- **The discs `{|g(ζ)| < ρ}` are small**, uniformly for all coordinates `g` with the germ `ζ exp G(w, ζ)`. -/
theorem eventually_small {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {G : W × ℂ → ℂ} {w₀ : W} (hG : Perturbation.IsHolFam G w₀) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ∀ᶠ w in 𝓝 w₀, ∀ g : ℂ → ℂ, IsDiscMap g → (∀ ζ, ‖ζ‖ < r → g ζ = ζ * Complex.exp (G (w, ζ))) → ∀ z, ‖g z‖ < ρ → ‖z‖ < r := by
  obtain ⟨O, Γ, Γ', r', hO, h0, hr', h1, h2⟩ := Perturbation.exists_discFamilies_full (ι := Unit) (G := fun _ => G) fun _ => hG
  have a1 : ContinuousAt (Γ' ()).G (w₀, 0) := ((Γ' ()).smooth w₀ h0 0).continuousAt
  have a2 : ∀ᶠ q : W × ℂ in 𝓝 (w₀, (0 : ℂ)), ‖(Γ' ()).G q‖ < min r r' := a1.norm.eventually (gt_mem_nhds (by change ‖(Γ' ()).G (w₀, 0)‖ < _; rw [(Γ' ()).zero w₀ h0, norm_zero]; exact lt_min hr hr'))
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 a2
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hU, hO.mem_nhds h0] with w hw hwO g hg hgr z hz
  have h3 : ‖(Γ' ()).G (w, g z)‖ < min r r' := hUV ⟨hw, hρV (mem_ball_zero_iff.2 hz)⟩
  have h4 := (h1 () w hwO (g z)).1
  rw [h2 () w hwO _ (h3.le.trans (min_le_right _ _)), ← hgr _ (h3.trans_le (min_le_left _ _))] at h4
  rw [← hg.inj h4]; exact h3.trans_le (min_le_left _ _)

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E₀ Q] [IsManifold 𝓘(ℝ, E₀) ∞ Q] {n : ℕ} {H : StableHamiltonian E₀ Q n}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {m : ℕ} {δ₀ : OrbitsStar H → ℝ} {𝔅 : BuildingDisks B}

theorem center_mem_disc (u : RawEnd B) : u.pt ∈ (𝔅.chart u.pt).symm '' closedBall 0 1 := ⟨0, mem_closedBall_self zero_le_one, by
  have := (𝔅.chart u.pt).left_inv (𝔅.isHolChart u.pt_mem).1.1; rwa [(𝔅.isHolChart u.pt_mem).1.2.1] at this⟩

/-- The discs are connected. -/
theorem disc_mem_component (u : RawEnd B) {z : ℂ} (hz : ‖z‖ ≤ 1) : (𝔅.chart u.pt).symm z ∈ connectedComponent u.pt :=
  (((convex_closedBall (0 : ℂ) 1).isPreconnected).image _ ((𝔅.chart u.pt).continuousOn_symm.mono (𝔅.isHolChart u.pt_mem).2)).subset_connectedComponent (center_mem_disc u) ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩

/-- The disc at an end does not contain another end. -/
theorem disc_ne {u v : RawEnd B} (huv : u.pt ≠ v.pt) {z : ℂ} (hz : ‖z‖ ≤ 1) : (𝔅.chart u.pt).symm z ≠ v.pt := fun e =>
  Set.disjoint_left.1 (𝔅.disjoint_disc u.pt_mem v.pt_mem huv) ⟨z, mem_closedBall_zero_iff.2 hz, e⟩ (center_mem_disc v)

/-- **A trivial cylinder in coordinates which agree with the coordinates `φ'`, `φ` of the cylinder near its punctures.** -/
theorem isCyl_of_germ (hB : B.IsBuilding m δ₀) {k : AlmostComplexStructure E2 (NodedSurface.sigma Y).S} {g : RawEnd B → ℂ → ℂ} {x y : RawEnd B} (h : B.IsCylPair x.pt y.pt) (hgx : IsDiscMap (g x)) (hgy : IsDiscMap (g y))
    {φ φ' : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ} (C : ((NodedSurface.sigma Y).withJ k).IsCylCoord y.pt x.pt φ φ') {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hx : ∀ z, ‖z‖ < 1 → ‖g x z‖ < ρ → φ' ((𝔅.chart x.pt).symm z) = g x z) (hy : ∀ z, ‖z‖ < 1 → ‖g y z‖ < ρ → φ ((𝔅.chart y.pt).symm z) = g y z) :
    ((discsAt 𝔅 RawEnd.pt g).scale ρ).IsCyl (connectedComponent x.pt) x y φ'.symm φ.symm (ρ : ℂ)⁻¹ ∧ (∀ t, HolCurve k φ'.symm t) ∧ ∀ t, HolCurve k φ.symm t := by
  have hcc : connectedComponent y.pt = connectedComponent x.pt := (connectedComponent_eq h.2.2.1).symm
  have t1 : ∀ t, t ∈ φ.target := fun t => C.target ▸ mem_univ t
  have t2 : ∀ t, t ∈ φ'.target := fun t => C.target' ▸ mem_univ t
  have hsrc : φ.source = connectedComponent x.pt \ {x.pt} := C.source.trans (congrArg (· \ {x.pt}) hcc)
  have hp0 : φ.symm 0 = y.pt := (congrArg φ.symm C.pos.2.1.symm).trans (φ.left_inv C.pos.1)
  have hq0 : φ'.symm 0 = x.pt := (congrArg φ'.symm C.neg.2.1.symm).trans (φ'.left_inv C.neg.1)
  have inv : ∀ w : ℂ, w ≠ 0 → φ'.symm w = φ.symm w⁻¹ := C.inv
  have eq0 : ∀ a c, φ'.symm a = φ.symm c ↔ a * c = 1 := fun a c => by
    rcases eq_or_ne a 0 with rfl | ha
    · refine ⟨fun e => ?_, fun e => by simp at e⟩
      have h3 : φ.symm c ∈ φ.source := φ.map_target (t1 c)
      rw [hsrc, ← e, hq0] at h3
      exact absurd rfl h3.2
    · rw [inv a ha]
      refine ⟨fun e => ?_, fun e => by rw [eq_inv_of_mul_eq_one_right e]⟩
      rw [← φ.symm.injOn (t1 _) (t1 _) e, mul_inv_cancel₀ ha]
  have cov : ∀ w ∈ connectedComponent x.pt, w = φ'.symm 0 ∨ ∃ t, w = φ.symm t := fun w hw => by
    rcases eq_or_ne w x.pt with rfl | hw'
    · exact Or.inl hq0.symm
    · exact Or.inr ⟨φ w, (φ.left_inv (hsrc.symm ▸ ⟨hw, hw'⟩)).symm⟩
  have cov' : ∀ w ∈ connectedComponent x.pt, w = φ.symm 0 ∨ ∃ t, w = φ'.symm t := fun w hw => by
    rcases cov w hw with rfl | ⟨t, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · rcases eq_or_ne t 0 with rfl | ht
      · exact Or.inl rfl
      · exact Or.inr ⟨t⁻¹, ((eq0 _ _).2 (inv_mul_cancel₀ ht)).symm⟩
  have memφ : ∀ t, φ.symm t ∈ connectedComponent x.pt := fun t => (hsrc.subset (φ.map_target (t1 t))).1
  have memφ' : ∀ t, φ'.symm t ∈ connectedComponent x.pt := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [hq0]; exact mem_connectedComponent
    · rw [inv t ht]; exact memφ _
  have hne : y.pt ≠ x.pt := h.ne hB
  have sx : ∀ z, ‖z‖ < 1 → ‖g x z‖ < ρ → (𝔅.chart x.pt).symm z = φ'.symm (g x z) := fun z hz hg => by
    rcases cov' _ (disc_mem_component (𝔅 := 𝔅) x hz.le) with e | ⟨t, e⟩
    · exact absurd (e.trans hp0) (disc_ne (𝔅 := 𝔅) hne.symm hz.le)
    · rw [← hx z hz hg, e, φ'.right_inv (t2 t)]
  have sy : ∀ z, ‖z‖ < 1 → ‖g y z‖ < ρ → (𝔅.chart y.pt).symm z = φ.symm (g y z) := fun z hz hg => by
    rcases cov _ (hcc ▸ disc_mem_component (𝔅 := 𝔅) y hz.le) with e | ⟨t, e⟩
    · exact absurd (e.trans hq0) (disc_ne (𝔅 := 𝔅) hne hz.le)
    · rw [← hy z hz hg, e, φ.right_inv (t1 t)]
  have n1 : ∀ t : ℂ, ‖(ρ : ℂ)⁻¹ * t‖ < 1 ↔ ‖t‖ < ρ := fun t => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le, inv_mul_lt_iff₀ hρ, mul_one]
  -- the discs at the ends
  have key : ∀ (u : RawEnd B) (ψ : OpenPartialHomeomorph (NodedSurface.sigma Y).S ℂ), (∀ t, t ∈ ψ.target) → IsDiscMap (g u) → (∀ z, ‖z‖ < 1 → ‖g u z‖ < ρ → (𝔅.chart u.pt).symm z = ψ.symm (g u z)) →
      ∀ t, (ψ.symm t ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D u ↔ ‖t‖ < ρ) ∧ (‖t‖ < ρ → ((discsAt 𝔅 RawEnd.pt g).scale ρ).h u (ψ.symm t) = (ρ : ℂ)⁻¹ * t) := by
    intro u ψ ht hu hs t
    have hp : ‖t‖ < ρ → ∃ z, ‖z‖ < 1 ∧ g u z = t ∧ (𝔅.chart u.pt).symm z = ψ.symm t := fun hlt => by
      obtain ⟨z, hz, rfl⟩ := hu.onto t (hlt.trans_le hρ1)
      exact ⟨z, hz, rfl, hs z hz hlt⟩
    refine ⟨⟨fun hd => ?_, fun hlt => ?_⟩, fun hlt => ?_⟩
    · obtain ⟨h1, h2⟩ := hd
      obtain ⟨z, hz, e⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 h1
      rw [← e, discsAt_h RawEnd.pt_mem hz.le] at h2
      have h3 := (hs z hz h2).symm.trans e
      rwa [← ψ.symm.injOn (ht _) (ht _) h3]
    · obtain ⟨z, hz, e1, e2⟩ := hp hlt
      exact ⟨(mem_discsAt_iff RawEnd.pt_mem).2 ⟨z, hz, e2⟩, by rw [← e2, discsAt_h RawEnd.pt_mem hz.le, e1]; exact hlt⟩
    · obtain ⟨z, hz, e1, e2⟩ := hp hlt
      change (discsAt 𝔅 RawEnd.pt g).h u (ψ.symm t) / ρ = _
      rw [← e2, discsAt_h RawEnd.pt_mem hz.le, e1, div_eq_inv_mul]
  have kx := key x φ' t2 hgx sx
  have ky := key y φ t1 hgy sy
  have hsub : ∀ u : RawEnd B, ∀ p ∈ ((discsAt 𝔅 RawEnd.pt g).scale ρ).D u, p ∈ connectedComponent u.pt := fun u p hp => by
    obtain ⟨z, hz, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 hp.1
    exact disc_mem_component u hz.le
  refine ⟨⟨?_, hsub x, fun p hp => hcc ▸ hsub y p hp, memφ', memφ, fun t u e => φ'.symm.injOn (t2 _) (t2 _) e, fun t u e => φ.symm.injOn (t1 _) (t1 _) e, eq0, cov', cov, fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩,
    fun t => C.neg.holCurve_symm (t2 t), fun t => C.pos.holCurve_symm (t1 t)⟩
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ.le]; exact (one_le_inv₀ hρ).2 hρ1
  · rw [n1]; exact (kx t).1
  · rw [n1]; exact (ky t).1
  · exact (kx t).2 ((n1 t).1 ht)
  · exact (ky t).2 ((n1 t).1 ht)

/-- The pairs of ends of the trivial cylinders. -/
abbrev CylPairs (B : BuildingData H (NodedSurface.sigma Y)) : Type := {w : RawEnd B × RawEnd B // B.IsCylPair w.1.pt w.2.pt}

/-- **The trivial cylinders of a building as a family of cylinders**, for all pairs of ends `𝔓` with an orientation `up` and levels `ℓ` which are those of the building at the punctures, and for all discs in which the cylinders have the form `IsCyl`. -/
theorem cylHypFree_of_level (hB : B.IsBuilding m δ₀) {𝔓 : EndPairs (RawEnd B)} {F : Set (RawEnd B)} {up : RawEnd B → Prop} {ℓ : RawEnd B → ℤ} (hl : IsLevel 𝔓 up ℓ) (hup : ∀ x : RawEnd B, x.pt ∈ B.punct → (up x ↔ x.pt ∈ B.posAll))
    (hℓ : ∀ x : RawEnd B, x.pt ∈ B.punct → ℓ x = B.floor x.pt) (hAF : ∀ x : RawEnd B, B.IsTrivialCyl x.pt → x ∈ 𝔓.A ∪ F) {l : List (CylPairs B)} (hnd : l.Nodup) {𝔇 : EndDiscs (NodedSurface.sigma Y).S (RawEnd B)} {g : RawEnd B → ℂ → ℂ}
    (hD : ∀ x, 𝔇.D x ⊆ (discsAt 𝔅 RawEnd.pt g).D x) {g₁ g₂ : CylPairs B → ℂ → (NodedSurface.sigma Y).S} {s : CylPairs B → ℂ} (hh : ∀ i : CylPairs B, 𝔇.IsCyl (connectedComponent i.1.1.pt) i.1.1 i.1.2 (g₁ i) (g₂ i) (s i)) :
    CylHypFree univ 𝔇 𝔓 F ⟨fun i : CylPairs B => connectedComponent i.1.1.pt, fun i => i.1.1, fun i => i.1.2, g₁, g₂, s⟩ up ℓ l := by
  have cong : ∀ i : CylPairs B, ∀ w ∈ connectedComponent i.1.1.pt, B.IsTrivialCyl w := fun i w hw => (BuildingData.isTrivialCyl_congr (connectedComponent_eq hw)).1 i.2.2.2.2
  have p₁ : ∀ i : CylPairs B, i.1.1.pt ∈ B.punct := fun i => Or.inr i.2.1
  have p₂ : ∀ i : CylPairs B, i.1.2.pt ∈ B.punct := fun i => Or.inl i.2.2.1
  refine ⟨hl, hnd, fun i _ => hh i, fun i _ => hAF _ i.2.2.2.2, fun i _ => hAF _ (cong i _ i.2.2.2.1), fun i _ h => ?_, fun i _ => (hup _ (p₂ i)).2 i.2.2.1, fun i _ => ?_, fun _ _ => subset_univ _, fun i _ j _ hij => ?_, fun i _ x _ h4 h5 => ?_⟩
  · exact Set.disjoint_left.1 hB.disjoint_punct ((hup _ (p₁ i)).1 h) i.2.1
  · change ℓ i.1.1 ≤ ℓ i.1.2
    rw [hℓ _ (p₁ i), hℓ _ (p₂ i)]; exact (congrArg (Nat.cast (R := ℤ)) (i.2.floor_eq hB)).ge
  · rw [Set.disjoint_left]
    intro w hw hw'
    have h6 : connectedComponent i.1.1.pt = connectedComponent j.1.1.pt := (connectedComponent_eq hw).trans (connectedComponent_eq hw').symm
    obtain ⟨-, -, z', -, -, -, -, -, -, h7⟩ := BuildingData.IsTrivialCyl.exists_punct hB i.2.2.2.2
    have h8 : j.1.1.pt = i.1.1.pt := (h7 _ j.2.1 (h6 ▸ mem_connectedComponent)).trans (h7 _ i.2.1 mem_connectedComponent).symm
    have h9 : B.IsCylPair i.1.1.pt j.1.2.pt := h8 ▸ j.2
    exact hij (Subtype.ext (Prod.ext (RawEnd.pt_injective hB h8.symm) (RawEnd.pt_injective hB (i.2.unique_right hB h9))))
  · rw [Set.disjoint_left]
    rintro w hw hw'
    obtain ⟨z, hz, rfl⟩ := (mem_discsAt_iff RawEnd.pt_mem).1 (hD x hw)
    have h7 : x.pt ∈ connectedComponent i.1.1.pt := by
      rw [connectedComponent_eq hw', ← connectedComponent_eq (disc_mem_component (𝔅 := 𝔅) x hz.le)]; exact mem_connectedComponent
    obtain ⟨z₁, hz₁, z₂, hz₂, m1, m2, -, -, m3, m4⟩ := BuildingData.IsTrivialCyl.exists_punct hB i.2.2.2.2
    rcases IsTrivialCyl_punct i.2.2.2.2 (x.pt_mem.elim (fun h => BuildingData.punct_subset_special h) Or.inr) h7 with h8 | h8
    · exact h5 (RawEnd.pt_injective hB ((m3 _ h8 h7).trans (m3 _ i.2.2.1 i.2.2.2.1).symm))
    · exact h4 (RawEnd.pt_injective hB ((m4 _ h8 h7).trans (m4 _ i.2.1 mem_connectedComponent).symm))

variable {K : Type} [Finite K] {I' : K → Type} [∀ b, Finite (I' b)] {Y' : ∀ b, I' b → NodalSurface 0} {C : ∀ b, BuildingData H (NodedSurface.sigma (Y' b))} {k' : K → ℕ} {δ₁ : K → OrbitsStar H → ℝ}
  {e : ∀ b, (NodedSurface.sigma (Y' b)).S → (NodedSurface.sigma Y).S} (hC : ∀ b, (C b).IsBuilding (k' b) (δ₁ b)) (hR : ∀ b, (C b).IsRestr B (e b)) (hI : ∀ b, IsEmpty (IfacePair (C b)))

/-- **The trivial cylinders of a building** as data for `exists_partGluing`, for all discs in which they have the form `IsCyl`. -/
theorem exists_cylHypFree (hB : B.IsBuilding m δ₀) (hcov : ∀ x, ¬ B.IsTrivialCyl x → x ∈ ⋃ b, range (e b)) (hnot : ∀ b y, ¬ B.IsTrivialCyl (e b y)) :
    ∃ (ι : Type) (_ : Finite ι) (l : List ι) (up : RawEnd B → Prop) (ℓ : RawEnd B → ℤ) (e₁ e₂ : ι → RawEnd B), (∀ i, B.IsCylPair (e₁ i).pt (e₂ i).pt) ∧ (⋃ i ∈ l, connectedComponent (e₁ i).pt) = {y | ∀ b, y ∉ range (e b)} ∧
      ∀ (𝔇 : EndDiscs (NodedSurface.sigma Y).S (RawEnd B)) (g : RawEnd B → ℂ → ℂ), (∀ x, 𝔇.D x ⊆ (discsAt 𝔅 RawEnd.pt g).D x) → ∀ (g₁ g₂ : ι → ℂ → (NodedSurface.sigma Y).S) (s : ι → ℂ),
        (∀ i, 𝔇.IsCyl (connectedComponent (e₁ i).pt) (e₁ i) (e₂ i) (g₁ i) (g₂ i) (s i)) → ∀ (c : ∀ i, (Y i).nodes → ℂ) (ρ : ℝ),
          CylHypFree univ 𝔇 (((rawPairs B c).scaleBy ρ).without (innerEnds hC hR hI)) (range Sum.inr) ⟨fun i => connectedComponent (e₁ i).pt, e₁, e₂, g₁, g₂, s⟩ up ℓ l := by
  classical
  let ι : Type := CylPairs B
  have hfE : Finite (RawEnd B) := by
    have : Finite (FreePunct B) := (hB.finite_neg.union hB.finite_pos).to_subtype
    infer_instance
  let _ : Fintype ι := Fintype.ofFinite ι
  have cong : ∀ i : ι, ∀ w ∈ connectedComponent i.1.1.pt, B.IsTrivialCyl w := fun i w hw => (BuildingData.isTrivialCyl_congr (connectedComponent_eq hw)).1 i.2.2.2.2
  have hloc : LocallyConnectedSpace (NodedSurface.sigma Y).S := ChartedSpace.locallyConnectedSpace E2 _
  have hin : ∀ x : RawEnd B, B.IsTrivialCyl x.pt → x ∉ innerEnds hC hR hI := by
    rintro _ h ⟨b, x', rfl⟩
    rw [RawEnd.pt_map] at h; exact hnot b _ h
  have hAF : ∀ x : RawEnd B, x ∉ innerEnds hC hR hI → x ∈ (rawPairs B (fun _ _ => 0)).A \ innerEnds hC hR hI ∪ range Sum.inr := fun x hx => by
    rcases x with x | x
    exacts [Or.inl ⟨⟨x, rfl⟩, hx⟩, Or.inr ⟨x, rfl⟩]
  have hnode : ∀ i (x : nodalPts (Y i)), (.inl ⟨i, x⟩ : RawEnd B) ∉ innerEnds hC hR hI → B.IsIface ⟨i, x.1⟩ ⟨i, (partner x).1⟩ ∨ B.IsIface ⟨i, (partner x).1⟩ ⟨i, x.1⟩ := fun i x => iface_of_notMem_inner hC hR hI hB hcov
  refine ⟨ι, inferInstance, Finset.univ.toList, fun x => x.pt ∈ B.posAll, fun x => B.floor x.pt, fun i => i.1.1, fun i => i.1.2, fun i => i.2, ?_, fun 𝔇 g hD g₁ g₂ s hh c ρ => ?_⟩
  · ext y
    constructor
    · intro hy b ⟨w, hw⟩
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hy
      exact hnot b w (hw ▸ cong i y hi)
    · intro hy
      have ht : B.IsTrivialCyl y := by
        by_contra h; exact (mem_iUnion.1 (hcov y h)).elim hy
      obtain ⟨z, hz, z', hz', m1, m2, -⟩ := BuildingData.IsTrivialCyl.exists_punct hB ht
      obtain ⟨x, hx⟩ := RawEnd.exists_pt (B := B) (Or.inl (Or.inl hz))
      obtain ⟨x', hx'⟩ := RawEnd.exists_pt (B := B) (Or.inl (Or.inr hz'))
      have hp : B.IsCylPair x'.pt x.pt := by
        rw [hx, hx']
        exact ⟨hz', hz, connectedComponent_eq m2 ▸ m1, (BuildingData.isTrivialCyl_congr (connectedComponent_eq m2)).1 ht⟩
      refine mem_iUnion₂.2 ⟨⟨(x', x), hp⟩, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
      change y ∈ connectedComponent x'.pt
      rw [hx', ← connectedComponent_eq m2]; exact mem_connectedComponent
  · refine cylHypFree_of_level hB ⟨?_, ?_⟩ (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun x hx => hAF x (hin x hx)) (Finset.nodup_toList _) hD hh
    · rintro _ ⟨⟨⟨i, x⟩, rfl⟩, hx⟩
      change (⟨i, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll ↔ (⟨i, x.1⟩ : (NodedSurface.sigma Y).S) ∉ B.posAll
      rcases hnode i x hx with h | h
      · have a1 : (⟨i, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll := Or.inr ⟨_, h⟩
        have a2 : (⟨i, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∈ B.negAll := Or.inr ⟨_, h⟩
        exact ⟨fun h' => (Set.disjoint_left.1 hB.disjoint_punct h' a2).elim, fun h' => (h' a1).elim⟩
      · have a1 : (⟨i, (partner x).1⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll := Or.inr ⟨_, h⟩
        have a2 : (⟨i, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.negAll := Or.inr ⟨_, h⟩
        exact ⟨fun _ h' => Set.disjoint_left.1 hB.disjoint_punct h' a2, fun _ => a1⟩
    · rintro _ ⟨⟨⟨i, x⟩, rfl⟩, hx⟩ hu
      change (⟨i, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll at hu
      change (B.floor ⟨i, x.1⟩ : ℤ) < B.floor ⟨i, (partner x).1⟩
      rcases hnode i x hx with h | h
      · rw [h.2]; push_cast; exact lt_add_one _
      · exact (Set.disjoint_left.1 hB.disjoint_punct hu (Or.inr ⟨_, h⟩)).elim

end SFT
