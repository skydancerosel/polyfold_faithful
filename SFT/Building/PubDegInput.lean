import SFT.Building.PubDegeneration

/-!
# The degeneration of a convergent sequence of buildings

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4 and 4.5.

* `SideChart.lift`, `SideChart.app_seq`, `SideChart.esc_iff`: the relation between a coordinate and the maps `φ_n`, for sequences.
* **`PubLim.Deg`**, `PubLim.exists_deg`: the data `DegInput` for the maps `φ_n` of a sequence with `PubLim`, along an ultrafilter, with the properties of the coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure

noncomputable section

namespace SFT

namespace SideChart

variable {𝒰 : Ultrafilter ℕ} {Z : ℕ → NodalSurface 0} {f : ∀ n, ℂ → (Z n).S} {c : ℕ → ℂ} {W : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} {A : ∀ n, ℝ → Set (Z n).S} (h : SideChart 𝒰 f c W A)
include h

theorem lift (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 2) {ζ : ℕ → ℂ} (hζ : Tendsto ζ 𝒰 (𝓝 z)) : ∃ ζ' : ℕ → ℂ, Tendsto ζ' 𝒰 (𝓝 z) ∧ ∀ᶠ n in 𝒰, (W n).symm (ζ n) = f n (ζ' n) := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  refine exists_lift_seq (T := fun n z' => (W n).symm (ζ n) = f n z') h𝒰 hζ fun ε hε => ?_
  have hb := hζ.norm.eventually ((lt_mem_nhds (half_lt_self h0)).and (gt_mem_nhds hz1))
  filter_upwards [h.inv (‖z‖ / 2) ε (half_pos h0) hε, hb] with n h1 h2
  exact h1 _ h2.1.le h2.2

theorem app_seq {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ < 1) {ζ : ℕ → ℂ} (hζ : Tendsto ζ 𝒰 (𝓝 z)) : (∀ᶠ n in 𝒰, f n (ζ n) ∈ (W n).source) ∧ Tendsto (fun n => W n (f n (ζ n))) 𝒰 (𝓝 z) := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  let κ := min (‖z‖ / 2) ((1 - ‖z‖) / 2)
  have hκ : 0 < κ := lt_min (by linarith) (by linarith)
  have hb := hζ.norm.eventually ((lt_mem_nhds (half_lt_self h0)).and (gt_mem_nhds (show ‖z‖ < 1 - (1 - ‖z‖) / 2 by linarith)))
  have key : ∀ ε, 0 < ε → ∀ᶠ n in 𝒰, f n (ζ n) ∈ (W n).source ∧ ‖W n (f n (ζ n)) - ζ n‖ ≤ ε := fun ε hε => by
    filter_upwards [h.app κ ε hκ hε, hb] with n h1 h2
    exact h1 _ ((min_le_left _ _).trans h2.1.le) (h2.2.le.trans (by linarith [min_le_right (‖z‖ / 2) ((1 - ‖z‖) / 2)]))
  refine ⟨(key 1 one_pos).mono fun n hn => hn.1, ?_⟩
  have h1 : Tendsto (fun n => dist (ζ n) (W n (f n (ζ n)))) 𝒰 (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [key (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]; linarith [hn.2]
  exact (tendsto_iff_of_dist h1).1 hζ

theorem esc_iff (hA : ∀ n κ κ', κ ≤ κ' → A n κ ⊆ A n κ') (t : ∀ n, (Z n).S) :
    (∀ κ, 0 < κ → ∀ᶠ n in 𝒰, t n ∈ A n κ) ↔ ((∀ᶠ n in 𝒰, t n ∈ (W n).source) ∧ Tendsto (fun n => W n (t n)) 𝒰 (𝓝 0) ∧ Tendsto (fun n => c n / W n (t n)) 𝒰 (𝓝 0)) := by
  constructor
  · intro h1
    have key : ∀ ε, 0 < ε → ∀ᶠ n in 𝒰, t n ∈ (W n).source ∧ ‖W n (t n)‖ < ε ∧ ‖c n / W n (t n)‖ < ε := fun ε hε => by
      have hκ : 0 < min (ε / 2) (1 / 4) := lt_min (half_pos hε) (by norm_num)
      have hκ' := min_le_left (ε / 2) (1 / 4)
      filter_upwards [h1 _ hκ, h.sub _ hκ (min_le_right _ _)] with n h2 h3
      obtain ⟨a1, a2, a3⟩ := h3 _ h2
      refine ⟨a1, by linarith, ?_⟩
      by_cases hc : c n = 0
      · rw [hc, zero_div, norm_zero]; exact hε
      · have a4 := a3.resolve_left hc
        have a5 : 0 < ‖W n (t n)‖ := (mul_pos_iff_of_pos_left (by linarith)).1 ((norm_pos_iff.2 hc).trans a4)
        rw [norm_div, div_lt_iff₀ a5]; nlinarith
    refine ⟨(key 1 one_pos).mono fun n hn => hn.1, Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n hn => ?_, Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n hn => ?_⟩
    · rw [dist_zero_right]; exact hn.2.1
    · rw [dist_zero_right]; exact hn.2.2
  · rintro ⟨h1, h2, h3⟩ κ hκ
    have hκ0 : 0 < min (κ / 2) (1 / 4) := lt_min (half_pos hκ) (by norm_num)
    have h2' := (tendsto_zero_iff_norm_tendsto_zero.1 h2).eventually (gt_mem_nhds hκ0)
    have h3' := (tendsto_zero_iff_norm_tendsto_zero.1 h3).eventually (gt_mem_nhds hκ0)
    filter_upwards [h1, h2', h3', h.sup _ hκ0 (min_le_right _ _), h.target] with n a1 a2 a3 a4 a5
    refine hA n _ _ (by linarith [min_le_left (κ / 2) (1 / 4)]) (a4 _ a1 a2 ?_)
    by_cases hc : c n = 0
    · exact Or.inl hc
    · have a6 := (W n).map_source a1
      rw [a5] at a6
      have a7 : 0 < ‖W n (t n)‖ := (norm_pos_iff.2 hc).trans (a6.2.resolve_left hc)
      rw [norm_div, div_lt_iff₀ a7] at a3
      exact Or.inr a3

omit h in
/-- The case of a point: the coordinate near the centre. -/
theorem lift_zero {W : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} {y : ∀ n, (Z n).S} (h : SideChart 𝒰 f (fun _ => 0) W fun n => pointSet (f n) (y n)) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hy : ∀ n, f n 0 = y n) {ζ : ℕ → ℂ} (hζ : Tendsto ζ 𝒰 (𝓝 0)) :
    ∃ ζ' : ℕ → ℂ, Tendsto ζ' 𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝒰, (W n).symm (ζ n) = f n (ζ' n) := by
  have hm : ∀ n κ κ', κ ≤ κ' → pointSet (f n) (y n) κ ⊆ pointSet (f n) (y n) κ' := fun n κ κ' h => union_subset_union_left _ (image_mono fun z hz => ⟨hz.1, hz.2.trans_le h⟩)
  have h1 : ∀ᶠ n in 𝒰, ζ n ∈ (W n).target := by
    filter_upwards [h.target, hζ.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))] with n a1 a2
    rw [a1]; exact ⟨a2, Or.inl rfl⟩
  have h2 := (h.esc_iff hm fun n => (W n).symm (ζ n)).2 ⟨h1.mono fun n hn => (W n).map_target hn, hζ.congr' (h1.mono fun n hn => ((W n).right_inv hn).symm), by simp only [zero_div]; exact tendsto_const_nhds⟩
  refine exists_lift_seq (T := fun n z' => (W n).symm (ζ n) = f n z') h𝒰 hζ fun ε hε => ?_
  filter_upwards [h2 (ε / 2) (half_pos hε), hζ.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < ε / 2 by simpa using half_pos hε))] with n a1 a2
  rcases a1 with ⟨z, hz, h3⟩ | ⟨_, h3⟩
  · exact ⟨z, (norm_sub_le _ _).trans (by linarith [hz.2]), h3.symm⟩
  · exact ⟨0, by rw [zero_sub, norm_neg]; linarith, by rw [hy]; exact h3.symm⟩

omit h in
theorem app_zero {W : ∀ n, OpenPartialHomeomorph (Z n).S ℂ} {y : ∀ n, (Z n).S} (h : SideChart 𝒰 f (fun _ => 0) W fun n => pointSet (f n) (y n)) (hy : ∀ n, f n 0 = y n) {ζ : ℕ → ℂ} (hζ : Tendsto ζ 𝒰 (𝓝 0)) :
    (∀ᶠ n in 𝒰, f n (ζ n) ∈ (W n).source) ∧ Tendsto (fun n => W n (f n (ζ n))) 𝒰 (𝓝 0) := by
  have hm : ∀ n κ κ', κ ≤ κ' → pointSet (f n) (y n) κ ⊆ pointSet (f n) (y n) κ' := fun n κ κ' h => union_subset_union_left _ (image_mono fun z hz => ⟨hz.1, hz.2.trans_le h⟩)
  have h1 := (h.esc_iff hm fun n => f n (ζ n)).1 fun κ hκ => by
    filter_upwards [hζ.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < κ by simpa using hκ))] with n hn
    by_cases h0 : ζ n = 0
    · exact Or.inr ⟨1, by rw [h0, hy]⟩
    · exact Or.inl ⟨_, ⟨norm_pos_iff.2 h0, hn⟩, rfl⟩
  exact ⟨h1.1, h1.2.1⟩

end SideChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m}
  {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))} {𝒟 : SmallDiskStructure X} {l : SphereScale} {F : Set X.S} {𝒰 : Ultrafilter ℕ}

namespace PubLim

/-- **A degeneration for the maps `φ_n`**, with the properties of the coordinates. -/
structure Deg (P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn) (𝒟 : SmallDiskStructure X) (F : Set X.S) (𝒰 : Ultrafilter ℕ) where
  inp : DegInput 𝒰 𝒟 Z
  φ_eq : inp.φ = P.φ
  neck : ∀ x, P.NeckCoords 𝒟 𝒰 x (inp.c x) (inp.W x) (inp.W (partner x))
  A_eq : ∀ x n, inp.A x n = PubMap.nbhd (P.φ n) (P.gl n) (P.Γ n) (P.pt n) 𝒟 x
  coord : ∀ q ∉ General.nodalPts X, P1soHolChart X (inp.coord q) ∧ q ∈ (inp.coord q).source ∧ inp.coord q q = 0 ∧ closedBall 0 16 ⊆ (inp.coord q).target ∧ ∀ z, ‖z‖ ≤ 16 → (inp.coord q).symm z ∉ General.nodalPts X ∧ (z ≠ 0 → (inp.coord q).symm z ∉ F)
  coords : ∀ q ∉ General.nodalPts X, SideChart 𝒰 (fun n z => P.φ n ((inp.coord q).symm z)) (fun _ => 0) (inp.coords q) fun n => pointSet (fun z => P.φ n ((inp.coord q).symm z)) (P.φ n q)
  centre : ∀ q ∉ General.nodalPts X, ∀ᶠ n in 𝒰, P.φ n q ∈ (inp.coords q n).source ∧ inp.coords q n (P.φ n q) = 0

variable (P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn)

theorem exists_nodalPair {x y : X.S} (h : s(x, y) ∈ X.nodes) : ∃ x' : General.nodalPts X, x'.1 = x ∧ (partner x').1 = y :=
  ⟨⟨x, (mem_nodalPts_of_mem_nodes h).1⟩, rfl, congrArg Subtype.val (mem_nodes_iff (x := ⟨x, (mem_nodalPts_of_mem_nodes h).1⟩) (y := ⟨y, (mem_nodalPts_of_mem_nodes h).2⟩) |>.1 h).symm⟩

/-- **The maps `φ_n` give a degeneration.** -/
theorem exists_deg (w : WideDisks P.χ 𝒟 F l) (hF : F.Finite) (hE : P.E ⊆ F) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : Nonempty (P.Deg 𝒟 F 𝒰) := by
  classical
  obtain ⟨c, W, hc, hN⟩ := exists_symm_choice (τ := partner (X := X)) partner_partner partner_ne (R := fun x c a b => P.NeckCoords 𝒟 𝒰 x c a b) (P.exists_neckCoords w hE h𝒰) fun x c a b h => h.swap h𝒰
  have hne : Nonempty X.S := inferInstance
  have hq0 : ∀ q : X.S, ∃ (ψ : OpenPartialHomeomorph X.S ℂ) (V : ∀ n, OpenPartialHomeomorph (Z n).S ℂ), q ∉ General.nodalPts X → (P1soHolChart X ψ ∧ q ∈ ψ.source ∧ ψ q = 0 ∧ closedBall 0 16 ⊆ ψ.target ∧ ∀ z, ‖z‖ ≤ 16 → ψ.symm z ∉ General.nodalPts X ∧ (z ≠ 0 → ψ.symm z ∉ F)) ∧
      SideChart 𝒰 (fun n z => P.φ n (ψ.symm z)) (fun _ => 0) V (fun n => pointSet (fun z => P.φ n (ψ.symm z)) (P.φ n q)) ∧ ∀ᶠ n in 𝒰, P.φ n q ∈ (V n).source ∧ V n (P.φ n q) = 0 := fun q => by
    by_cases hq : q ∈ General.nodalPts X
    · exact ⟨(p1so_exists_holChart X q).choose, fun n => (p1so_exists_holChart (Z n) (P.φ n q)).choose, fun h => absurd hq h⟩
    · obtain ⟨ψ, V, h⟩ := P.exists_pointCoords w hE h𝒰 hq hF
      exact ⟨ψ, V, fun _ => h⟩
  choose ψ V hV using hq0
  have hM : ∀ᶠ n in 𝒰, PubMap B (Bn n) P.χ P.r (P.φ n) (P.gl n) (P.Γ n) (P.pt n) := h𝒰 P.map
  -- the relation between `c` and the curves
  have hgc : ∀ x, ∀ᶠ n in 𝒰, (P.gl n x.1 (partner x).1 ↔ c x n ≠ 0) := fun x => by
    rcases (hN x).glued with h | h
    · exact h.mono fun n hn => ⟨fun _ => hn.2, fun _ => hn.1⟩
    · exact h.1.mono fun n hn => ⟨fun h' => absurd h' hn.1, fun h' => absurd (h.2 n) h'⟩
  have hpt : ∀ x, ∀ᶠ n in 𝒰, c x n = 0 → (W x n).symm 0 = P.pt n x.1 := fun x => by
    rcases (hN x).glued with h | h
    · exact h.mono fun n hn h' => absurd h' hn.2
    · exact h.1.mono fun n hn _ => hn.2.1
  have hsub : ∀ z ∈ ball (0 : ℂ) 1, z ∈ neckTarget 0 := fun z hz => ⟨mem_ball_zero_iff.1 hz, Or.inl rfl⟩
  have hy : ∀ q ∉ General.nodalPts X, ∀ n, P.φ n ((ψ q).symm 0) = P.φ n q := fun q hq n => by
    have h1 := (hV q hq).1; rw [← h1.2.2.1, (ψ q).left_inv h1.2.1]
  let D : DegInput 𝒰 𝒟 Z :=
    { φ := P.φ
      injOn := hM.mono fun n hn => hn.injOn
      coord := ψ
      coords := V
      coord_hol := fun q hq => ⟨(hV q hq).1.1, (hV q hq).1.2.1, (hV q hq).1.2.2.1, (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))).trans (hV q hq).1.2.2.2.1⟩
      coord_notMem := fun q hq z hz => ((hV q hq).1.2.2.2.2 z ((mem_ball_zero_iff.1 hz).le.trans (by norm_num))).1
      coords_hol := fun q hq => by
        filter_upwards [(hV q hq).2.1.hol, (hV q hq).2.1.target] with n h1 h2
        exact ⟨h1, fun z hz => by rw [h2]; exact hsub z hz⟩
      coords_symm := fun q hq z hz ζ hζ => by
        by_cases h0 : z = 0
        · subst h0; exact (hV q hq).2.1.lift_zero h𝒰 (hy q hq) hζ
        · exact (hV q hq).2.1.lift h𝒰 h0 ((mem_ball_zero_iff.1 hz).trans (by norm_num)) hζ
      coords_app := fun q hq z hz ζ hζ => by
        by_cases h0 : z = 0
        · subst h0; exact (hV q hq).2.1.app_zero (hy q hq) hζ
        · exact (hV q hq).2.1.app_seq h0 (mem_ball_zero_iff.1 hz) hζ
      c := c
      W := W
      c_partner := fun x n => congrFun (hc x) n
      c_lim := fun x => (hN x).lim
      W_hol := fun x => (hN x).side.hol
      W_target := fun x => (hN x).side.target.mono fun n hn z => by rw [hn]; rfl
      W_partner := fun x => (hN x).symm
      W_nodes := by
        have : Finite (General.nodalPts X) := (General.finite_nodalPts X).to_subtype
        filter_upwards [hM, eventually_all.2 hgc, eventually_all.2 hpt] with n a1 a2 a3 p
        constructor
        · intro hp
          obtain ⟨x, y, hxy, hg, rfl⟩ := (a1.nodes_iff p).1 hp
          obtain ⟨x, rfl, rfl⟩ := exists_nodalPair hxy
          have h1 : c x n = 0 := not_not.1 fun h => hg ((a2 x).2 h)
          exact ⟨x, h1, by rw [a3 x h1, a3 (partner x) (by rw [hc]; exact h1)]; rfl⟩
        · rintro ⟨x, h1, rfl⟩
          rw [a3 x h1, a3 (partner x) (by rw [hc]; exact h1)]
          exact (a1.nodes_iff _).2 ⟨x.1, (partner x).1, pair_mem x, fun h => (a2 x).1 h h1, rfl⟩
      W_symm := fun x z hz hz1 ζ hζ => (hN x).side.lift h𝒰 hz (by linarith) hζ
      W_app := fun x z hz hz1 ζ hζ => (hN x).side.app_seq hz hz1 hζ
      A := fun x n => PubMap.nbhd (P.φ n) (P.gl n) (P.Γ n) (P.pt n) 𝒟 x
      A_esc := fun x t => (hN x).side.esc_iff (fun n κ κ' h => PubMap.nbhd_mono h) t
      A_disc := fun x κ h0 h1 => Eventually.of_forall fun n q hq hqx => by
        have e : 𝒟.pt x (𝒟.chart x q) = q := (𝒟.chart x).left_inv hq.1
        refine Or.inl ⟨𝒟.chart x q, ⟨norm_pos_iff.2 fun h => hqx ?_, hq.2⟩, congrArg (P.φ n) e⟩
        rw [← e, h, WideDisks.pt_zero]
      A_inv := fun x κ h0 h1 => hM.mono fun n hn q hq h => hn.of_mem_nbhd w h1 hq h
      A_disjoint := fun x y hxy => by
        filter_upwards [hM, hgc x] with n a1 a2 h
        exact a1.nbhd_disjoint w hxy fun e hg => a2.1 hg (h e)
      A_mono := fun x n κ κ' h => PubMap.nbhd_mono h
      cover := hM.mono fun n hn t => (hn.cover_limC t).imp id fun ⟨x, hx⟩ => ⟨x, fun κ _ => Or.inr (Or.inl hx)⟩ }
  exact ⟨⟨D, rfl, hN, fun _ _ => rfl, fun q hq => (hV q hq).1, fun q hq => (hV q hq).2.1, fun q hq => (hV q hq).2.2⟩⟩

end PubLim

end SFT
