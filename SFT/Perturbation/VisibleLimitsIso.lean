import SFT.Perturbation.VisibleLimitsNecks

/-!
# Visible limits, 7: the two limits are isomorphic

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

* `VisSeq.exists_regEmb`: the limit of the maps of a `VisSeq`, on all pieces.
* `VisSeq.exists_isoLim`: if nothing is lost, then the maps converge also in the necks.
* `VisSeq.angle_unit`, `VisSeq.angle`: the angles at the interfaces are preserved. The angles belong to the domains, hence they are not changed by hidden parts.
* **`VisSeq.exists_iso`**: let `B_n → B` and `B'_n → B'`, where the maps of `B_n` and `B'_n` agree off a part which is hidden in the ends of `B`. If `B` and `B'` have the same numbers, then `B` and `B'` are isomorphic.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

open BuildingData BuildingLim NodedSurface

variable {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}
  {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}

namespace VisSeq

variable (S : VisSeq κ δ L L' J) {j : J}

variable [T2Space Q] [CompactSpace Q]

/-! ### The limit on all pieces -/

theorem mem_reg {q : (X (S.p j)).S} : q ∈ S.reg j ↔ inc X (S.p j) q ∉ (NodedSurface.sigma X).nodalPts ∧ inc X (S.p j) q ∉ B.punct :=
  ⟨fun h => ⟨fun h1 => h.1 (nodal_piece.1 h1), h.2⟩, fun h => ⟨fun h1 => h.1 (nodal_piece.2 h1), h.2⟩⟩

theorem mem_reg' {q : (X' (S.p' j)).S} : q ∈ S.reg' j ↔ inc X' (S.p' j) q ∉ (NodedSurface.sigma X').nodalPts ∧ inc X' (S.p' j) q ∉ B'.punct :=
  ⟨fun h => ⟨fun h1 => h.1 (nodal_piece.1 h1), h.2⟩, fun h => ⟨fun h1 => h.1 (nodal_piece.2 h1), h.2⟩⟩

theorem exists_inc (x : (NodedSurface.sigma X).S) : ∃ j, ∃ q : (X (S.p j)).S, x = inc X (S.p j) q := by
  obtain ⟨c, q⟩ := x
  obtain ⟨j, rfl⟩ := S.p.surjective c
  exact ⟨j, q, rfl⟩

/-- **The limit of the maps `φ_n` on all pieces.** -/
theorem exists_regEmb : ∃ (e : ∀ j, (X (S.p j)).S → (X' (S.p' j)).S) (F : (NodedSurface.sigma X).S → (NodedSurface.sigma X').S) (ν : ℕ → ℕ) (d : ℕ → ℝ), RegEmb B B' F ν d ∧ (∀ j q, F (inc X (S.p j) q) = inc X' (S.p' j) (e j q)) ∧
    (∀ j, EqOn (e j) (S.lim j) (S.reg j)) ∧ (∀ j, Continuous (e j)) ∧ (∀ j, Injective (e j)) ∧ ∀ j q, e j q ∈ S.reg' j ↔ q ∈ S.reg j := by
  choose e h1 h2 h3 h4 h5 using S.exists_ext
  have he : ∀ j, IsHolEmb (X (S.p j)) (X' (S.p' j)) (e j) := fun j => ⟨h3 j, h2 j, (h4 j).2⟩
  obtain ⟨F, hF, hF'⟩ := isEmb_of_pieces S.p S.p' he
  obtain ⟨ν, d, n1, n2, n3⟩ := S.exists_floors
  refine ⟨e, F, ν, d, ⟨hF, fun z => ?_, n1, n2, fun z hz hz' => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩, hF', h1, fun j => (he j).continuous, h3, h5⟩
  · obtain ⟨j, q, rfl⟩ := S.exists_inc z
    rw [hF']; exact S.mem_reg'.symm.trans ((h5 j q).trans S.mem_reg)
  all_goals
    obtain ⟨j, q, rfl⟩ := S.exists_inc z
    have hq : q ∈ S.reg j := S.mem_reg.2 ⟨hz, hz'⟩
    rw [hF', h1 j hq]
  · exact (S.values_lim n1 n3 hq).1
  · exact (S.values_lim n1 n3 hq).2.1
  · exact (S.values_lim n1 n3 hq).2.2
  · exact S.mark_lim hq

/-- **If nothing is lost, then the maps converge also in the necks.** -/
theorem exists_isoLim (j : J) (e : (X (S.p j)).S ≃ₜ (X' (S.p' j)).S) (h1 : EqOn e (S.lim j) (S.reg j)) (h2 : ∀ q, e q ∈ S.reg' j ↔ q ∈ S.reg j) :
    ∃ φ₀ : (X (S.p j)).Iso (X' (S.p' j)), (∀ q, φ₀.φ q = e q) ∧ IsoLim (Φ (S.p j)) (Φ' (S.p' j)) (fun n => S.φ n j) φ₀ := by
  obtain ⟨Γ, hf, hR, hΓ, hΓ'⟩ := S.exists_loops
  have hB := S.isBuilding
  have hB' := S.isBuilding'
  have hM := L.mapsTend (S.mem_μ j) (S.μ_notMem j) hB S.three_le S.pos S.isShape hΓ (l := L.s) (d := fun _ => 0) fun e _ => by simp only [sub_self]; exact tendsto_const_nhds
  have hM' := L'.mapsTend (S.mem_μ' j) (S.μ'_notMem j) hB' S.three_le S.pos S.isShape' hΓ' (l := L'.s) (d := fun _ => 0) fun e _ => by simp only [sub_self]; exact tendsto_const_nhds
  have hst := hB.stableWith_sharp S.three_le S.pos hf hR (S.mem_μ j) (h := S.μ_notMem j) fun _ => 0
  have hst' := hB'.stableWith_sharp S.three_le S.pos hf hR (S.mem_μ' j) (h := S.μ'_notMem j) fun _ => 0
  obtain ⟨φ₀, k1, k2, k3⟩ := exists_limit_of_regular (Φ := S.Ψ j) (Φ' := S.Ψ' j) (fun n => S.ψ n j) separated_prod separated_prod hM hM' hst hst' (S.finite_reg j) (S.finite_reg' j)
    (fun x hx h => h.1 hx) (fun x hx h => h.1 hx) e h2 (fun q hq t ht => by rw [h1 hq]; exact S.lim_spec hq ht) (fun q hq t ht => by rw [h1 hq] at ht; exact S.lim_symm hq ht)
  refine ⟨⟨φ₀.φ, φ₀.holo, fun i => i.elim0, φ₀.nodes⟩, k1, fun t x ht => ?_, k3⟩
  rcases ht with ht | ⟨hx, ht⟩
  · exact Or.inl (k2 t x ht)
  · have hx' : φ₀.φ x ∈ General.nodalPts (X' (S.p' j)) := (mem_nodalPts_iso φ₀).2 hx
    have key : ∀ ε > 0, ε ≤ 1 → ∀ᶠ n in 𝒰, (S.φ n j).φ (t n) ∈ (S.Ψ' j).neckNbhd ⟨φ₀.φ x, hx'⟩ ε n := fun ε hε hε1 => by
      obtain ⟨ρ, hρ, -, h4⟩ := k3 ε hε hε1
      obtain ⟨x', h5, h6⟩ := h4 ⟨x, hx⟩
      obtain rfl : (⟨φ₀.φ x, hx'⟩ : General.nodalPts (X' (S.p' j))) = x' := Subtype.ext h5
      filter_upwards [h6, (S.Ψ j).mem_neckNbhd_of_esc (x := ⟨x, hx⟩) ht hρ] with n k1 k2 using k1 k2
    refine Or.inr ⟨hx', (key 1 one_pos le_rfl).mono fun n h => h.1, ?_, ?_⟩
    · refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)] with n h
      rw [dist_zero_right]; exact h.2.1.trans_le (min_le_left _ _)
    · refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)] with n h
      rw [dist_zero_right]; exact h.2.2.trans_le (min_le_left _ _)

/-! ### The angles -/

section Angle

variable {S} {φ₀ : (X (S.p j)).Iso (X' (S.p' j))} (h : IsoLim (Φ (S.p j)) (Φ' (S.p' j)) (fun n => S.φ n j) φ₀) (hfl : ∀ q, B'.floor (inc X' (S.p' j) (φ₀.φ q)) = B.floor (inc X (S.p j) q))

variable (S) in
omit [T2Space Q] [CompactSpace Q] in
include hfl in
theorem ifaceAt (x : General.nodalPts (X (S.p j))) : IfaceAt B' (S.p' j) (imgNode φ₀ x) ↔ IfaceAt B (S.p j) x := by
  simp only [IfaceAt, BuildingData.IsIface, partner_imgNode]
  have h1 : ∀ x, B'.floor (inc X' (S.p' j) (imgNode φ₀ x).1) = B.floor (inc X (S.p j) x.1) := fun x => hfl x.1
  rw [h1, h1]
  refine and_congr_left fun _ => iff_of_true ?_ ?_
  · rw [← partner_imgNode]; exact mem_nodes_sigma.2 ⟨_, _, rfl, rfl⟩
  · exact mem_nodes_sigma.2 ⟨_, _, rfl, rfl⟩

variable (S) in
include h hfl in
/-- **The angles in the limit.** -/
theorem angle_unit (A : AngleLim Φ B Bn) (A' : AngleLim Φ' B' Bn') {x : General.nodalPts (X (S.p j))} (hx : IfaceAt B (S.p j) x) {q : ℂ}
    (hq : q = deriv (readLim (𝒟 (S.p j)) (𝒟' (S.p' j)) φ₀ x) 0 * deriv (readLim (𝒟 (S.p j)) (𝒟' (S.p' j)) φ₀ (partner x)) 0) :
    A'.dir₀ (S.p' j) (imgNode φ₀ x) = q / ‖q‖ * A.dir₀ (S.p j) x := by
  have hq0 : q ≠ 0 := hq ▸ mul_ne_zero (deriv_readLim_ne φ₀ x) (deriv_readLim_ne φ₀ _)
  have hx' := (S.ifaceAt hfl x).2 hx
  have key : ∀ qn : ι → ℂ, Tendsto qn 𝒰 (𝓝 q) → (∀ᶠ n in 𝒰, A'.dir (S.p' j) (imgNode φ₀ x) n = qn n / ‖qn n‖ * A.dir (S.p j) x n) →
      A'.dir₀ (S.p' j) (imgNode φ₀ x) = q / ‖q‖ * A.dir₀ (S.p j) x := fun qn h1 h2 => by
    refine tendsto_nhds_unique (A'.tendsto _ _ hx') (((h1.div ((Complex.continuous_ofReal.tendsto _).comp h1.norm) ?_).mul (A.tendsto _ _ hx)).congr' (h2.mono fun n a => a.symm))
    exact_mod_cast (norm_pos_iff.2 hq0).ne'
  by_cases hc : ∀ᶠ n in 𝒰, (Φ (S.p j)).c x n ≠ 0
  · -- the neck is glued
    refine key _ (hq ▸ h.tendsto_ratio x hc) ?_
    filter_upwards [hc, h.unbroken x hc, A.c_eq _ x hx, A'.c_eq _ _ hx'] with n a b k1 k2
    refine eq_of_dir (r := ‖(Φ' (S.p' j)).c (imgNode φ₀ x) n‖ / ‖(Φ (S.p j)).c x n‖) (div_pos (norm_pos_iff.2 b) (norm_pos_iff.2 a)) (A.norm _ _ n) (A'.norm _ _ n) ?_
    have k3 : ((‖(Φ (S.p j)).c x n‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 a).ne'
    have k4 : A.dir (S.p j) x n = (Φ (S.p j)).c x n / ‖(Φ (S.p j)).c x n‖ := by rw [eq_div_iff k3, mul_comm]; exact k1.symm
    rw [k4, Complex.ofReal_div, div_mul_div_cancel₀ a, div_mul_eq_mul_div, ← k2]
  · -- the interface is not glued
    have hc : ∀ᶠ n in 𝒰, (Φ (S.p j)).c x n = 0 := (Ultrafilter.eventually_not.2 hc).mono fun n a => not_not.1 a
    have hcp : ∀ᶠ n in 𝒰, (Φ (S.p j)).c (partner x) n = 0 := hc.mono fun n a => by rwa [(Φ (S.p j)).c_partner]
    have h1 := (h.tendsto_deriv x hc).mul (h.tendsto_deriv (partner x) hcp)
    rw [← hq] at h1
    refine key _ h1 ?_
    filter_upwards [hc, h1.eventually_ne hq0, h.broken x hc, h.broken (partner x) hcp, A.angle_n _ x hx, A'.angle_n _ _ hx', (Φ (S.p j)).W_hol x, (Φ (S.p j)).W_hol (partner x),
      (Φ' (S.p' j)).W_hol (imgNode φ₀ x), (Φ' (S.p' j)).W_hol (imgNode φ₀ (partner x)), (Φ (S.p j)).W_target x, (Φ (S.p j)).W_target (partner x), (Φ' (S.p' j)).W_target (imgNode φ₀ x),
      (Φ' (S.p' j)).W_target (imgNode φ₀ (partner x))] with n a b c c' e e' f1 f2 f3 f4 g1 g2 g3 g4
    have m1 := (g1 0).2 ⟨by simp, Or.inl a⟩
    have m2 := (g2 0).2 ⟨by simp, Or.inl (((Φ (S.p j)).c_partner x n).trans a)⟩
    have m3 := (g3 0).2 ⟨by simp, Or.inl c.1⟩
    have m4 := (g4 0).2 ⟨by simp, Or.inl c'.1⟩
    obtain ⟨w, hw⟩ := dProd_surjective f1 f2 (((Φ (S.p j)).W x n).map_target m1) (((Φ (S.p j)).W (partner x) n).map_target m2) (A.dir (S.p j) x n)
    have hwA := (e a w).2 ⟨1, one_pos, by rw [hw]; simp⟩
    have hwB : Prod.map (dIso (S.φ n j) (((Φ (S.p j)).W x n).symm 0)) (dIso (S.φ n j) (((Φ (S.p j)).W (partner x) n).symm 0)) w ∈
        (Bn' n).angle (inc (Z' n) (S.p' j) (((Φ' (S.p' j)).W (imgNode φ₀ x) n).symm 0)) (inc (Z' n) (S.p' j) (((Φ' (S.p' j)).W (partner (imgNode φ₀ x)) n).symm 0)) := by
      have h2 := mem_image_of_mem (Prod.map ((S.f n).D (inc (Z n) (S.p j) (((Φ (S.p j)).W x n).symm 0))) ((S.f n).D (inc (Z n) (S.p j) (((Φ (S.p j)).W (partner x) n).symm 0)))) hwA
      rw [← (S.agree n).angle] at h2
      rw [S.f_inc, S.f_inc, D_piece (S.f n) (S.φ n j) (S.f_inc n j), D_piece (S.f n) (S.φ n j) (S.f_inc n j), c.2, c'.2] at h2
      rwa [partner_imgNode]
    obtain ⟨r, hr, h3⟩ := (e' c.1 _).1 hwB
    have h4 := dProd_dIso f1 f2 f3 f4 (S.φ n j) (((Φ (S.p j)).W x n).map_target m1) (((Φ (S.p j)).W (partner x) n).map_target m2)
      (c.2 ▸ ((Φ' (S.p' j)).W (imgNode φ₀ x) n).map_target m3) (c'.2 ▸ ((Φ' (S.p' j)).W (imgNode φ₀ (partner x)) n).map_target m4) w
    rw [c.2, c'.2, hw, ((Φ (S.p j)).W x n).right_inv m1, ((Φ (S.p j)).W (partner x) n).right_inv m2] at h4
    rw [partner_imgNode, h4] at h3
    exact eq_of_dir hr (A.norm _ _ n) (A'.norm _ _ n) h3

variable (S) in
include h hfl in
/-- **The limit preserves the angles.** -/
theorem angle (A : AngleLim Φ B Bn) (A' : AngleLim Φ' B' Bn') {x : General.nodalPts (X (S.p j))} (hx : IfaceAt B (S.p j) x) (w : E2 × E2) :
    Prod.map (dIso φ₀ x.1) (dIso φ₀ (partner x).1) w ∈ B'.angle (inc X' (S.p' j) (φ₀.φ x.1)) (inc X' (S.p' j) (φ₀.φ (partner x).1)) ↔
      w ∈ B.angle (inc X (S.p j) x.1) (inc X (S.p j) (partner x).1) := by
  have h1 := A'.angle _ _ ((S.ifaceAt hfl x).2 hx) (Prod.map (dIso φ₀ x.1) (dIso φ₀ (partner x).1) w)
  rw [partner_imgNode] at h1
  refine h1.trans ((A.angle _ x hx w).trans ?_).symm
  have h2 := dProd_dIso ((𝒟 (S.p j)).hol x) ((𝒟 (S.p j)).hol (partner x)) ((𝒟' (S.p' j)).hol (imgNode φ₀ x)) ((𝒟' (S.p' j)).hol (imgNode φ₀ (partner x))) φ₀ ((𝒟 (S.p j)).mem x)
    ((𝒟 (S.p j)).mem (partner x)) ((𝒟' (S.p' j)).mem (imgNode φ₀ x)) ((𝒟' (S.p' j)).mem (imgNode φ₀ (partner x))) w
  rw [(𝒟 (S.p j)).zero, (𝒟 (S.p j)).zero] at h2
  set q := deriv (readLim (𝒟 (S.p j)) (𝒟' (S.p' j)) φ₀ x) 0 * deriv (readLim (𝒟 (S.p j)) (𝒟' (S.p' j)) φ₀ (partner x)) 0 with hq
  have hq0 : q ≠ 0 := mul_ne_zero (deriv_readLim_ne φ₀ x) (deriv_readLim_ne φ₀ _)
  have hn : ((‖q‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hq0).ne'
  rw [S.angle_unit h hfl A A' hx hq]
  have h3 : ∀ r : ℝ, dProd ((𝒟' (S.p' j)).chart (imgNode φ₀ x)) ((𝒟' (S.p' j)).chart (imgNode φ₀ (partner x))) (imgNode φ₀ x).1 (imgNode φ₀ (partner x)).1
      (Prod.map (dIso φ₀ x.1) (dIso φ₀ (partner x).1) w) = r * (q / ‖q‖ * A.dir₀ (S.p j) x) ↔
      dProd ((𝒟 (S.p j)).chart x) ((𝒟 (S.p j)).chart (partner x)) x.1 (partner x).1 w = (r / ‖q‖ : ℝ) * A.dir₀ (S.p j) x := fun r => by
    refine Iff.trans (Eq.congr_left (h2 : _ = q * _)) ?_
    rw [show (r : ℂ) * (q / ‖q‖ * A.dir₀ (S.p j) x) = q * ((r / ‖q‖ : ℝ) * A.dir₀ (S.p j) x) by push_cast; ring]
    exact mul_right_inj' hq0
  constructor
  · rintro ⟨r, hr, h4⟩
    refine ⟨r * ‖q‖, mul_pos hr (norm_pos_iff.2 hq0), (h3 _).2 ?_⟩
    rwa [mul_div_cancel_right₀ _ (norm_pos_iff.2 hq0).ne']
  · rintro ⟨r, hr, h4⟩
    exact ⟨_, div_pos hr (norm_pos_iff.2 hq0), (h3 _).1 h4⟩

end Angle

/-! ### The isomorphism -/

include S in
/-- **The two limits are isomorphic**, if they have the same numbers. -/
theorem exists_iso (A : AngleLim Φ B Bn) (A' : AngleLim Φ' B' Bn') (hinv : B'.partInv univ = B.partInv univ) (hneg : B'.neg.ncard = B.neg.ncard) :
    ∃ G : (NodedSurface.sigma X).Iso (NodedSurface.sigma X'), B.Rel (B'.pull G) := by
  have hB := S.isBuilding
  have hB' := S.isBuilding'
  have hκ := S.three_le
  have hδ := S.pos
  obtain ⟨e, F, ν, d, hF, h1, h2, h3, h4, h5⟩ := S.exists_regEmb
  have hsurj := hF.surjective hB hB' hκ hδ hinv hneg
  obtain ⟨htop, hν⟩ := hF.top_eq hB hB' hκ hδ hinv
  have hfl : ∀ z, B'.floor (F z) = B.floor z := fun z => (hF.floor hB hB' z).trans (hν _ (hB.floor_le z))
  have hes : ∀ j, Surjective (e j) := fun j q' => by
    obtain ⟨z, hz⟩ := hsurj (inc X' (S.p' j) q')
    obtain ⟨j', q, rfl⟩ := S.exists_inc z
    rw [h1] at hz
    obtain rfl : j' = j := S.p'.injective (congrArg Sigma.fst hz)
    exact ⟨q, inc_injective X' _ hz⟩
  let eh : ∀ j, (X (S.p j)).S ≃ₜ (X' (S.p' j)).S := fun j => Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (e j) ⟨h4 j, hes j⟩) (h3 j)
  choose φ₀ k1 k2 using fun j => S.exists_isoLim j (eh j) (h2 j) (h5 j)
  obtain ⟨G, hG⟩ := exists_sigmaIso S.p S.p' φ₀
  have hGF : ∀ z, G.φ z = F z := fun z => by
    obtain ⟨j, q, rfl⟩ := S.exists_inc z
    rw [hG, h1, k1]; rfl
  have hfl' : (B'.pull G).floor = B.floor := funext fun z => (congrArg B'.floor (hGF z)).trans (hfl z)
  have hif : (B'.pull G).IsIface = B.IsIface := by funext z z'; simp only [BuildingData.IsIface, hfl']
  refine ⟨G, ⟨Set.ext fun z => ?_, Set.ext fun z => ?_, Set.ext fun z => ?_, hfl', ?_, fun z hz => ?_, d, fun z hz => ?_⟩⟩
  · change G.φ z ∈ B'.neg ↔ _
    rw [hGF, hB'.mem_neg_iff, hB.mem_neg_iff, hF.negAll_iff hB hB' hκ hδ, hfl]
  · change G.φ z ∈ B'.mark ↔ _
    rw [hGF, hF.mark_iff hB hB']
  · change G.φ z ∈ B'.pos ↔ _
    rw [hGF, hB'.mem_pos_iff, hB.mem_pos_iff, hF.posAll_iff hB hB' hκ hδ, hfl, htop]
  · funext z z'
    by_cases h : B.IsIface z z'
    · obtain ⟨c, x, rfl, rfl⟩ := mem_nodes_sigma.1 h.1
      obtain ⟨j, rfl⟩ := S.p.surjective c
      ext w
      have m1 := S.angle (k2 j) (fun q => by rw [← hG, hGF, hfl]) A A' h w
      rw [← hG, ← hG, ← D_piece G (φ₀ j) (hG j), ← D_piece G (φ₀ j) (hG j)] at m1
      exact m1
    · rw [hB.angle_empty z z' h, (hB'.pull G hκ hδ).angle_empty z z' (by rwa [hif])]
  · exact (congrArg B'.u (hGF z)).trans (hF.values hB hB' hκ hδ hz).1
  · exact (congrArg B'.a (hGF z)).trans (hF.values hB hB' hκ hδ hz).2

end VisSeq

end SFT
