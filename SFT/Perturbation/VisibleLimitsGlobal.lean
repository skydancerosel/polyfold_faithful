import SFT.Perturbation.VisibleLimitsMap

/-!
# Visible limits, 3: the limit is an open embedding with closed image

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10, 12.3 and §18.1.

`reg` is the set of the points of a piece of `B` which are neither nodes nor punctures, `reg'` the one of `B'`. The limit `G : reg → reg'` of the maps `f_n` of a `VisSeq` is holomorphic, injective and open. It preserves `u` and the marked points, maps the floor `e` to the floor `ν(e)`, and `a` changes by a constant on every
floor. Its image is closed in `reg'`: near a point `p'` of the closure the maps `f_n⁻¹` converge or escape, since the levels are bounded and the images of points near `p'` do not enter the ends of `B`.

* `VisSeq.lim`: the limit map; `VisSeq.lim_spec`, `VisSeq.lim_mem`, `VisSeq.lim_symm`.
* `VisSeq.holMapAt_lim`, `VisSeq.injOn_lim`, `VisSeq.nhds_le_lim`.
* `VisSeq.values_lim`: the values of the floor, of `a` and `u`; `VisSeq.mark_lim`.
* **`VisSeq.mem_image_of_mem_closure`**: the image is closed in `reg'`.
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

open BuildingData BuildingLim

variable {ι : Type} {𝒰 : Ultrafilter ι} {I I' : Type} [Finite I] [Finite I'] {X : I → NodalSurface 0} {X' : I' → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {𝒟' : ∀ c, SmallDiskStructure (X' c)} {Z : ι → I → NodalSurface 0} {Z' : ι → I' → NodalSurface 0}
  {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Φ' : ∀ c, Degeneration 𝒰 (𝒟' c) fun n => Z' n c}
  {B : BuildingData H (NodedSurface.sigma X)} {B' : BuildingData H (NodedSurface.sigma X')}
  {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))} {Bn' : ∀ n, BuildingData H (NodedSurface.sigma (Z' n))}
  {κ : ℕ} {δ : OrbitsStar H → ℝ} {L : BuildingLim Φ B Bn} {L' : BuildingLim Φ' B' Bn'} {J : Type}

theorem holInto_of_withMarks {X : NodalSurface 0} {m : ℕ} {μ : Fin m ↪ X.S} {h : ∀ i, μ i ∉ General.nodalPts X} {f : ℂ → X.S} {z : ℂ} (hf : HolInto (withMarks X μ h) f z) : HolInto X f z :=
  let ⟨hc, ψ, hψ, hz, ha⟩ := hf
  ⟨hc, ψ, p1soHolChart_of_withMarks hψ, hz, ha⟩

theorem near_unique {c : I} {Ψ : Degeneration 𝒰 (𝒟 c) fun n => Z n c} {t : ∀ n, (Z n c).S} {x y : (X c).S} (h : Ψ.Lim t x) (h' : Near Ψ t y) : y = x := by
  rcases h' with h' | ⟨hy, h'⟩
  · exact Ψ.lim_unique h' h
  · exact absurd h' (Ψ.not_esc h _)

namespace VisSeq

variable (S : VisSeq κ δ L L' J) {j : J}

/-- The points of the piece `j` of `B` which are neither nodes nor punctures. -/
def reg (j : J) : Set (X (S.p j)).S := {q | q ∉ General.nodalPts (X (S.p j)) ∧ inc X (S.p j) q ∉ B.punct}

/-- The points of the piece `j` of `B'` which are neither nodes nor punctures. -/
def reg' (j : J) : Set (X' (S.p' j)).S := {q | q ∉ General.nodalPts (X' (S.p' j)) ∧ inc X' (S.p' j) q ∉ B'.punct}

theorem finite_reg (j : J) : ((S.reg j)ᶜ).Finite := by
  refine ((finite_nodalPts (X (S.p j))).union (S.isBuilding.finite_punct.preimage (inc_injective X (S.p j)).injOn)).subset fun q hq => ?_
  by_contra h
  exact hq ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩

theorem finite_reg' (j : J) : ((S.reg' j)ᶜ).Finite := by
  refine ((finite_nodalPts (X' (S.p' j))).union (S.isBuilding'.finite_punct.preimage (inc_injective X' (S.p' j)).injOn)).subset fun q hq => ?_
  by_contra h
  exact hq ⟨fun h1 => h (Or.inl h1), fun h1 => h (Or.inr h1)⟩

theorem isOpen_reg (j : J) : IsOpen (S.reg j) := by
  have := (S.finite_reg j).isClosed.isOpen_compl; rwa [compl_compl] at this

theorem isOpen_reg' (j : J) : IsOpen (S.reg' j) := by
  have := (S.finite_reg' j).isClosed.isOpen_compl; rwa [compl_compl] at this

variable [T2Space Q] [CompactSpace Q]

theorem exists_lim {q : (X (S.p j)).S} (hq : q ∈ S.reg j) : ∃ q' ∈ S.reg' j, ∀ t, (Φ (S.p j)).Lim t q → (Φ' (S.p' j)).Lim (fun n => (S.φ n j).φ (t n)) q' := by
  obtain ⟨r, hr, hr1, h, hh, h1, -⟩ := S.exists_limit hq.1 hq.2
  obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq.1
  have h2 : ∀ t, (Φ (S.p j)).Lim t q → (Φ' (S.p' j)).Lim (fun n => (S.φ n j).φ (t n)) (h 0) := fun t ht => by
    have := S.lim_of_convTo hq.1 hh m2 (by rw [m3]; exact mem_ball_self hr) hr1 ht
    rwa [m3] at this
  exact ⟨h 0, ⟨(Φ' (S.p' j)).lim_notMem (h2 _ ((Φ (S.p j)).lim_coord_self hq.1)), h1⟩, h2⟩

open Classical in
/-- **The limit of the maps `φ_n`** on the points which are neither nodes nor punctures. -/
def lim (j : J) (q : (X (S.p j)).S) : (X' (S.p' j)).S := if hq : q ∈ S.reg j then (S.exists_lim hq).choose else Classical.arbitrary _

variable {q : (X (S.p j)).S}

theorem lim_mem (hq : q ∈ S.reg j) : S.lim j q ∈ S.reg' j := by
  rw [lim, dif_pos hq]; exact (S.exists_lim hq).choose_spec.1

theorem lim_spec (hq : q ∈ S.reg j) {t : ∀ n, (Z n (S.p j)).S} (ht : (Φ (S.p j)).Lim t q) : (Φ' (S.p' j)).Lim (fun n => (S.φ n j).φ (t n)) (S.lim j q) := by
  rw [lim, dif_pos hq]; exact (S.exists_lim hq).choose_spec.2 t ht

theorem lim_eq (hq : q ∈ S.reg j) {t : ∀ n, (Z n (S.p j)).S} (ht : (Φ (S.p j)).Lim t q) {q' : (X' (S.p' j)).S} (h : (Φ' (S.p' j)).Lim (fun n => (S.φ n j).φ (t n)) q') : S.lim j q = q' :=
  (Φ' (S.p' j)).lim_unique (S.lim_spec hq ht) h

/-- The limit in the coordinate at `q`. -/
theorem exists_read (hq : q ∈ S.reg j) : ∃ r > 0, r ≤ 1 ∧ ∃ h : ℂ → (X' (S.p' j)).S, (S.Ψ' j).ConvTo (isoRead (S.Ψ j) (fun n => S.ψ n j) q) h (ball 0 r) ∧ ¬ Degeneration.LocalConst h 0 ∧ h 0 = S.lim j q ∧
    ∀ᶠ p in 𝓝 q, p ∈ ((Φ (S.p j)).coord q).source ∧ (Φ (S.p j)).coord q p ∈ ball (0 : ℂ) r ∧ S.lim j p = h ((Φ (S.p j)).coord q p) := by
  obtain ⟨r, hr, hr1, h, hh, h1, h2⟩ := S.exists_limit hq.1 hq.2
  obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq.1
  have h3 : ∀ᶠ p in 𝓝 q, p ∈ ((Φ (S.p j)).coord q).source ∧ (Φ (S.p j)).coord q p ∈ ball (0 : ℂ) r ∧ S.lim j p = h ((Φ (S.p j)).coord q p) := by
    filter_upwards [(((Φ (S.p j)).coord q).open_source.mem_nhds m2), (((Φ (S.p j)).coord q).continuousAt m2).eventually (isOpen_ball.mem_nhds (by rw [m3]; exact mem_ball_self hr)),
      (S.isOpen_reg j).mem_nhds hq] with p k1 k2 k3
    exact ⟨k1, k2, S.lim_eq k3 ((Φ (S.p j)).lim_coord_self k3.1) (S.lim_of_convTo hq.1 hh k1 k2 hr1 ((Φ (S.p j)).lim_coord_self k3.1))⟩
  refine ⟨r, hr, hr1, h, hh, h2, ?_, h3⟩
  rw [h3.self_of_nhds.2.2, m3]

theorem holMapAt_lim (hq : q ∈ S.reg j) : HolMapAt (X (S.p j)) (X' (S.p' j)) (S.lim j) q := by
  obtain ⟨r, hr, hr1, h, hh, -, h2, h3⟩ := S.exists_read hq
  obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq.1
  have hs0 : ((Φ (S.p j)).coord q).symm 0 = q := by rw [← m3, ((Φ (S.p j)).coord q).left_inv m2]
  refine ⟨(Φ (S.p j)).coord q, m1, m2, ?_⟩
  rw [m3]
  refine (holInto_of_withMarks (hh 0 (mem_ball_self hr)).1).congr ?_
  have h5 : Tendsto ((Φ (S.p j)).coord q).symm (𝓝 0) (𝓝 q) := by
    have := ((Φ (S.p j)).coord q).continuousAt_symm (m4 (mem_ball_self one_pos))
    rwa [ContinuousAt, hs0] at this
  have h4 := h5.eventually h3
  filter_upwards [h4, isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)] with z hz hz1
  rw [hz.2.2, ((Φ (S.p j)).coord q).right_inv (m4 hz1)]

theorem continuousAt_lim (hq : q ∈ S.reg j) : ContinuousAt (S.lim j) q := (S.holMapAt_lim hq).continuousAt

/-- **The limit of the inverse maps** at the image of `q`. -/
theorem lim_symm (hq : q ∈ S.reg j) {t' : ∀ n, (Z' n (S.p' j)).S} (ht : (Φ' (S.p' j)).Lim t' (S.lim j q)) : (Φ (S.p j)).Lim (fun n => (S.φ n j).symm.φ (t' n)) q := by
  obtain ⟨r, hr, hr1, h, hh, h1, h2, -⟩ := S.exists_read hq
  obtain ⟨m1, m2, m3, m4⟩ := (Φ (S.p j)).coord_hol q hq.1
  have hs0 : ((Φ (S.p j)).coord q).symm 0 = q := by rw [← m3, ((Φ (S.p j)).coord q).left_inv m2]
  obtain ⟨ζ, hζ, h3⟩ := (S.Ψ' j).exists_seq_eq hr (by
    filter_upwards [(S.Ψ j).coords_hol q hq.1] with n k z hz
    exact HolInto.comp_iso (HolInto.of_chart k.1 analyticAt_id (k.2 (ball_subset_ball hr1 hz))) (S.ψ n j)) hh h1 (t := t') (h2.symm ▸ ht)
  have h4 := (Φ (S.p j)).lim_coords q hq.1 0 (mem_ball_self one_pos) ζ hζ
  rw [hs0] at h4
  refine (Φ (S.p j)).lim_congr h4 (h3.mono fun n k => ?_)
  rw [← show (S.φ n j).φ (((Φ (S.p j)).coords q n).symm (ζ n)) = t' n from k, S.symm_φ]

theorem injOn_lim (j : J) : InjOn (S.lim j) (S.reg j) := fun q hq q₂ hq₂ h => by
  have h1 := S.lim_spec hq ((Φ (S.p j)).lim_coord_self hq.1)
  exact (Φ (S.p j)).lim_unique (S.lim_symm hq h1) (S.lim_symm hq₂ (h ▸ h1))

/-- **The limit is open.** -/
theorem nhds_le_lim (hq : q ∈ S.reg j) : 𝓝 (S.lim j q) ≤ map (S.lim j) (𝓝 q) := by
  obtain ⟨φ, ψ, hφ, hψ, hx, hs, ha⟩ := (S.holMapAt_lim hq).exists_read
  have hc := S.continuousAt_lim hq
  have e1 : ψ (S.lim j (φ.symm (φ q))) = ψ (S.lim j q) := by rw [φ.left_inv hx]
  have hcs : Tendsto φ.symm (𝓝 (φ q)) (𝓝 q) := by
    have := φ.continuousAt_symm (φ.map_source hx)
    rwa [ContinuousAt, φ.left_inv hx] at this
  rcases ha.eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h1 : ∀ᶠ p in 𝓝 q, p ∈ φ.source ∧ p ∈ S.reg j ∧ S.lim j p ∈ ψ.source ∧ ψ (S.lim j p) = ψ (S.lim j q) := by
      filter_upwards [φ.open_source.mem_nhds hx, (S.isOpen_reg j).mem_nhds hq, hc.eventually (ψ.open_source.mem_nhds hs), (φ.continuousAt hx).eventually h] with p k1 k2 k3 k4
      rw [φ.left_inv k1] at k4
      exact ⟨k1, k2, k3, k4.trans e1⟩
    have := neBot_punctured q
    obtain ⟨p, k1, k2⟩ := (Filter.Eventually.and (nhdsWithin_le_nhds h1 : ∀ᶠ p in 𝓝[≠] q, _) self_mem_nhdsWithin).exists
    exact k2 (S.injOn_lim j k1.2.1 hq (ψ.injOn k1.2.2.1 hs k1.2.2.2))
  · rw [e1] at h
    have h2 : 𝓝 (S.lim j q) = map ψ.symm (𝓝 (ψ (S.lim j q))) := by
      rw [ψ.symm.map_nhds_eq (ψ.map_source hs), ψ.left_inv hs]
    rw [h2]
    refine (map_mono h).trans ?_
    rw [Filter.map_map]
    have h3 : (ψ.symm ∘ fun z => ψ (S.lim j (φ.symm z))) =ᶠ[𝓝 (φ q)] S.lim j ∘ φ.symm := by
      filter_upwards [hcs.eventually (hc.eventually (ψ.open_source.mem_nhds hs))] with z hz using ψ.left_inv hz
    rw [Filter.map_congr h3, ← Filter.map_map]
    exact map_mono hcs

/-! ### The values along the limit -/

/-- **The floor, `a` and `u` along the limit.** -/
theorem values_lim {ν : ℕ → ℕ} {d : ℕ → ℝ} (hν : ∀ e ≤ B.top, ν e ≤ B'.top) (hd : ∀ e ≤ B.top, L'.g (ν e) = L.g e ∧ Tendsto (fun n => L.s e n + S.shift n (L.g e) - L'.s (ν e) n) 𝒰 (𝓝 (d e)))
    (hq : q ∈ S.reg j) : B'.floor (inc X' (S.p' j) (S.lim j q)) = ν (B.floor (inc X (S.p j) q)) ∧
      B'.a (inc X' (S.p' j) (S.lim j q)) = B.a (inc X (S.p j) q) + d (B.floor (inc X (S.p j) q)) ∧ B'.u (inc X' (S.p' j) (S.lim j q)) = B.u (inc X (S.p j) q) := by
  have h1 := (Φ (S.p j)).lim_coord_self hq.1
  have h2 := S.lim_spec hq h1
  obtain ⟨h3, h4⟩ := S.levels_of_lim hq.2 (S.lim_mem hq).2 (Or.inl h1) (Or.inl h2)
  have he := S.isBuilding.floor_le (inc X (S.p j) q)
  have he' := S.isBuilding'.floor_le (inc X' (S.p' j) (S.lim j q))
  obtain ⟨h5, h6⟩ := hd _ he
  have hfl : B'.floor (inc X' (S.p' j) (S.lim j q)) = ν (B.floor (inc X (S.p j) q)) := by
    rcases lt_trichotomy (B'.floor (inc X' (S.p' j) (S.lim j q))) (ν (B.floor (inc X (S.p j) q))) with h | h | h
    · exact absurd (L'.s_tendsto h (hν _ he) (h3.trans h5.symm)) (not_tendsto_atTop_of_tendsto_nhds ((h4.sub h6).congr fun n => by ring))
    · exact h
    · exact absurd (L'.s_tendsto h he' (h5.trans h3.symm)) (not_tendsto_atTop_of_tendsto_nhds ((h6.sub h4).congr fun n => by ring))
  refine ⟨hfl, ?_, ?_⟩
  · rw [hfl] at h4
    have := tendsto_nhds_unique h4 h6
    linarith
  · refine tendsto_nhds_unique (L'.u_near _ _ _ (S.lim_mem hq).2 (Or.inl h2)) ((L.u_near _ _ q hq.2 (Or.inl h1)).congr' ?_)
    filter_upwards [L.near_notMem_punct hq.2 (Or.inl h1), S.seen _ _ q hq.2 (Or.inl h1)] with n k1 k2
    rw [← S.f_inc]; exact ((S.agree n).comm_u _ k1 k2).symm

/-- **The limit preserves the marked points.** -/
theorem mark_lim (hq : q ∈ S.reg j) : inc X' (S.p' j) (S.lim j q) ∈ B'.mark ↔ inc X (S.p j) q ∈ B.mark := by
  obtain ⟨n⟩ : Nonempty ι := 𝒰.neBot.nonempty
  have hf : ∀ i, inc X (S.p j) (S.μ j i) ∈ B.free := fun i => (S.mem_μ j _).1 ⟨i, rfl⟩
  have hf' : ∀ i, inc X' (S.p' j) (S.μ' j i) ∈ B'.free := fun i => (S.mem_μ' j _).1 ⟨i, rfl⟩
  have hl : ∀ i, (Φ' (S.p' j)).Lim (fun n => (S.φ n j).φ (L.tr n (S.p j) (S.μ j i))) (S.μ' j i) := fun i => by
    simp only [S.tr_μ]; exact L'.tr_lim _ _ (hf' i)
  have hm : ∀ i, inc (Z' n) (S.p' j) (L'.tr n (S.p' j) (S.μ' j i)) ∈ (Bn' n).mark ↔ inc (Z n) (S.p j) (L.tr n (S.p j) (S.μ j i)) ∈ (Bn n).mark := fun i => by
    rw [← S.tr_μ, ← S.f_inc]; exact (S.agree n).mark _
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (S.mem_μ' j _).2 (Or.inl (Or.inr h))
    have h1 := S.lim_symm hq (hi ▸ hl i)
    simp only [S.symm_φ] at h1
    obtain rfl := (Φ (S.p j)).lim_unique h1 (L.tr_lim _ _ (hf i))
    have h2 := (hm i).1 ((L'.mark_iff n _ _).2 ⟨_, hi ▸ h, rfl⟩)
    obtain ⟨z, hz, h3⟩ := (L.mark_iff n _ _).1 h2
    exact L.tr_inj n _ (Or.inl (Or.inr hz)) (hf i) h3 ▸ hz
  · intro h
    obtain ⟨i, rfl⟩ := (S.mem_μ j _).2 (Or.inl (Or.inr h))
    rw [S.lim_eq hq (L.tr_lim _ _ (hf i)) (hl i)]
    have h2 := (hm i).2 ((L.mark_iff n _ _).2 ⟨_, h, rfl⟩)
    obtain ⟨z, hz, h3⟩ := (L'.mark_iff n _ _).1 h2
    exact L'.tr_inj n _ (Or.inl (Or.inr hz)) (hf' i) h3 ▸ hz

/-! ### The image is closed -/

/-- **The image of the limit is closed** in the set of the points of `B'` which are neither nodes nor punctures. -/
theorem mem_image_of_mem_closure {p' : (X' (S.p' j)).S} (hp' : p' ∈ S.reg' j) (hcl : p' ∈ closure (S.lim j '' S.reg j)) : p' ∈ S.lim j '' S.reg j := by
  have hB := S.isBuilding
  have hB' := S.isBuilding'
  obtain ⟨m1, m2, m3, m4⟩ := (Φ' (S.p' j)).coord_hol p' hp'.1
  set c := (Φ' (S.p' j)).coord p' with hc
  have hs0 : c.symm 0 = p' := by rw [← m3, c.left_inv m2]
  have hic : Continuous (inc X' (S.p' j)) := continuous_sigmaMk (σ := fun c => (X' c).S) (i := S.p' j)
  -- a disc of points of the same kind
  obtain ⟨ρ, hρ, hρ1, hρp⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ ∀ y ∈ ball (0 : ℂ) ρ, c.symm y ∈ S.reg' j ∧ B'.floor (inc X' (S.p' j) (c.symm y)) = B'.floor (inc X' (S.p' j) p') := by
    have h1 : ∀ᶠ p in 𝓝 p', p ∈ S.reg' j ∧ B'.floor (inc X' (S.p' j) p) = B'.floor (inc X' (S.p' j) p') :=
      Filter.Eventually.and ((S.isOpen_reg' j).mem_nhds hp') (hic.continuousAt.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hB'.floor_const _))
    have h5 : Tendsto c.symm (𝓝 0) (𝓝 p') := by
      have := c.continuousAt_symm (m4 (mem_ball_self one_pos))
      rwa [ContinuousAt, hs0] at this
    have h2 := h5.eventually h1
    obtain ⟨r', hr', h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    exact ⟨min r' 1, by positivity, min_le_right _ _, fun z hz => h3 z (ball_subset_ball (min_le_left _ _) hz)⟩
  -- points of the image near `p'`
  have hex : ∀ r > 0, ∃ q ∈ S.reg j, S.lim j q ∈ c.source ∧ c (S.lim j q) ∈ ball (0 : ℂ) r := fun r hr => by
    have h1 : ∀ᶠ p in 𝓝 p', p ∈ c.source ∧ c p ∈ ball (0 : ℂ) r :=
      Filter.Eventually.and (c.open_source.mem_nhds m2) ((c.continuousAt m2).eventually (isOpen_ball.mem_nhds (by rw [m3]; exact mem_ball_self hr)))
    obtain ⟨_, h2, q, hq, rfl⟩ := mem_closure_iff_nhds.1 hcl _ h1
    exact ⟨q, hq, h2⟩
  obtain ⟨q₁, hq₁, k1, k2⟩ := hex (ρ / 2) (by positivity)
  set z₁ := c (S.lim j q₁) with hz₁
  set s := ρ / 2 with hs
  have hs00 : 0 < s := by positivity
  rw [mem_ball_zero_iff] at k2
  have hball : ∀ y ∈ ball z₁ s, y ∈ ball (0 : ℂ) ρ := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' y z₁
    linarith
  have h0ball : (0 : ℂ) ∈ ball z₁ s := by rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; exact k2
  have hcz : c.symm z₁ = S.lim j q₁ := c.left_inv k1
  have hfl1 : B'.floor (inc X' (S.p' j) (S.lim j q₁)) = B'.floor (inc X' (S.p' j) p') := by
    rw [← hcz]; exact (hρp z₁ (hball _ (mem_ball_self hs00))).2
  have hl1 := (Φ (S.p j)).lim_coord_self hq₁.1
  obtain ⟨g1, g2⟩ := S.levels_of_lim hq₁.2 (S.lim_mem hq₁).2 (Or.inl hl1) (Or.inl (S.lim_spec hq₁ hl1))
  rw [hfl1] at g1 g2
  set D := B'.a (inc X' (S.p' j) (S.lim j q₁)) - B.a (inc X (S.p j) q₁) with hD
  -- the maps `φ_n⁻¹` on the disc
  have hL' : ∀ (ξ : ι → ℂ) (y : ℂ), y ∈ ball z₁ s → Tendsto ξ 𝒰 (𝓝 y) → (Φ' (S.p' j)).Lim (fun n => ((Φ' (S.p' j)).coords p' n).symm (ξ n)) (c.symm y) := fun ξ y hy hξ =>
    (Φ' (S.p' j)).lim_coords p' hp'.1 y (ball_subset_ball hρ1 (hball y hy)) ξ hξ
  have hP : ∀ (t : ∀ n, (Z' n (S.p' j)).S) (y : ℂ), y ∈ ball z₁ s → (Φ' (S.p' j)).Lim t (c.symm y) → (∀ᶠ n in 𝒰, inc (Z n) (S.p j) ((S.φ n j).symm.φ (t n)) ∉ (Bn n).punct) ∧
      (∀ᶠ n in 𝒰, (Bn n).floor (inc (Z n) (S.p j) ((S.φ n j).symm.φ (t n))) = L.g (B.floor (inc X (S.p j) q₁))) ∧
      Tendsto (fun n => (Bn' n).a (inc (Z' n) (S.p' j) (t n)) - (L.s (B.floor (inc X (S.p j) q₁)) n + S.shift n (L.g (B.floor (inc X (S.p j) q₁))))) 𝒰 (𝓝 (B'.a (inc X' (S.p' j) (c.symm y)) - D)) := fun t y hy ht => by
    obtain ⟨h1, h2⟩ := hρp y (hball y hy)
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [L'.near_notMem_punct h1.2 (Or.inl ht)] with n k k'
      rw [← S.punct_φ, S.φ_symm] at k'; exact k k'
    · filter_upwards [L'.floor_near _ _ _ (Or.inl ht)] with n k
      rw [← S.floor_φ, S.φ_symm, k, h2, g1]
    · have h3 := L'.a_near _ _ _ h1.2 (Or.inl ht)
      rw [h2] at h3
      exact (h3.sub g2).congr fun n => by ring
  have hcoords := (Φ' (S.p' j)).coords_hol p' hp'.1
  -- they do not enter the ends of `B`
  have hvis : ∀ (ξ : ι → ℂ) (y : ℂ), y ∈ ball z₁ s → Tendsto ξ 𝒰 (𝓝 y) → ∃ x, inc X (S.p j) x ∉ B.punct ∧ Near (Φ (S.p j)) (fun n => (S.φ n j).symm.φ (((Φ' (S.p' j)).coords p' n).symm (ξ n))) x := fun ξ y hy hξ => by
    let m : ℂ → ℂ := fun w => z₁ + ((s / (1 + ‖w‖) : ℝ) : ℂ) * w
    have hn : ∀ w : ℂ, 0 < 1 + ‖w‖ := fun w => by positivity
    have hm : Continuous m := by
      refine continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun w => (hn w).ne')).mul continuous_id)
    have hmb : ∀ w, m w ∈ ball z₁ s := fun w => by
      rw [mem_ball, dist_eq_norm]
      simp only [m, add_sub_cancel_left]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (hn w)]
      nlinarith
    let m' : ℂ → ℂ := fun v => ((1 / (s - ‖v - z₁‖) : ℝ) : ℂ) * (v - z₁)
    have hmm : ∀ v ∈ ball z₁ s, m (m' v) = v := fun v hv => by
      rw [mem_ball, dist_eq_norm] at hv
      have h1 : 0 < s - ‖v - z₁‖ := by linarith
      have h2 : ‖m' v‖ = ‖v - z₁‖ / (s - ‖v - z₁‖) := by
        simp only [m']
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
      have h3 : s / (1 + ‖m' v‖) = s - ‖v - z₁‖ := by
        rw [h2]; field_simp; ring
      simp only [m]
      rw [h3]
      simp only [m']
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel h1.ne', Complex.ofReal_one, one_mul]; ring
    have hm'c : Tendsto (fun n => m' (ξ n)) 𝒰 (𝓝 (m' y)) := by
      have h1 : (s - ‖y - z₁‖) ≠ 0 := by rw [mem_ball, dist_eq_norm] at hy; linarith
      have h2 : ContinuousAt m' y := by
        refine ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.div (by fun_prop) h1)) (by fun_prop)
      exact h2.tendsto.comp hξ
    have hTL : ∀ (ζ : ι → ℂ) (z : ℂ), Tendsto ζ 𝒰 (𝓝 z) → (Φ' (S.p' j)).Lim (fun n => ((Φ' (S.p' j)).coords p' n).symm (m (ζ n))) (c.symm (m z)) := fun ζ z hζ => hL' _ _ (hmb z) ((hm.tendsto z).comp hζ)
    obtain ⟨x, hx, hx'⟩ := S.visible (q := q₁) (T := fun n w => (S.φ n j).symm.φ (((Φ' (S.p' j)).coords p' n).symm (m w))) (α := fun w => B'.a (inc X' (S.p' j) (c.symm (m w))) - D) (fun K => by
        filter_upwards [hcoords] with n k
        exact ((S.φ n j).symm.φ.continuous.comp_continuousOn (((Φ' (S.p' j)).coords p' n).continuousOn_symm.comp hm.continuousOn fun w _ => k.2 (ball_subset_ball hρ1 (hball _ (hmb w))))))
      hq₁.2 (Or.inl (S.lim_symm hq₁ (by
        have h1 := hTL (fun _ => 0) 0 tendsto_const_nhds
        have h2 : c.symm (m 0) = S.lim j q₁ := by rw [show m 0 = z₁ by simp [m], hcz]
        rw [h2] at h1
        exact h1))) (fun ζ z hζ => (hP _ _ (hmb z) (hTL ζ z hζ)).1) (fun ζ z hζ => (hP _ _ (hmb z) (hTL ζ z hζ)).2.1) (by
        refine Continuous.sub ?_ continuous_const
        refine continuous_iff_continuousAt.2 fun w => ?_
        have h1 := hball _ (hmb w)
        exact ContinuousAt.comp (g := B'.a) (hB'.continuousAt (hρp _ h1).1.2).1 (hic.continuousAt.comp (ContinuousAt.comp (c.continuousAt_symm (m4 (ball_subset_ball hρ1 h1))) hm.continuousAt)))
      (fun ζ z hζ => by simp only [S.φ_symm]; exact (hP _ _ (hmb z) (hTL ζ z hζ)).2.2) hm'c
    refine ⟨x, hx, hx'.congr ?_⟩
    filter_upwards [hξ.eventually (isOpen_ball.mem_nhds hy)] with n k
    rw [hmm _ k]
  -- convergence or escape of `φ_n⁻¹` near `p'`
  obtain ⟨Γ, hf, hR, hΓ, hΓ'⟩ := S.exists_loops
  have halt : (S.Ψ j).Alternative (isoRead (S.Ψ' j) (fun n => (S.ψ n j).symm) p') 0 := by
    have hM := L.mapsTend (S.mem_μ j) (S.μ_notMem j) hB S.three_le S.pos S.isShape hΓ (l := L.s) (d := fun _ => 0) fun i _ => by
      simp only [sub_self]; exact tendsto_const_nhds
    have hst := hB.stableWith_sharp S.three_le S.pos hf hR (S.mem_μ j) (h := S.μ_notMem j) fun _ => 0
    have hV : {p | p ∈ c.source ∧ c p ∈ ball z₁ s} ∈ 𝓝 p' :=
      Filter.Eventually.and (c.open_source.mem_nhds m2) ((c.continuousAt m2).eventually (isOpen_ball.mem_nhds (by rw [m3]; exact h0ball)))
    obtain ⟨w, hw⟩ := exists_sharp_lim (𝒰 := 𝒰) Bn B.top Γ L.g (L.g (B.floor (inc X (S.p j) q₁))) L.s (L.s (B.floor (inc X (S.p j) q₁)))
    refine alternative_near (Φ := S.Ψ' j) (Φ' := S.Ψ j) (U' := fun n y => (Bn n).sharp B.top Γ L.g (fun j => L.s j n) (inc (Z n) (S.p j) y)) (fun n => (S.ψ n j).symm) hM.cont hM.lim hst hp'.1 hV
      (v := fun y => (w (B'.a (inc X' (S.p' j) y) - D), fun g => B'.rd g.1 (inc X' (S.p' j) y))) ?_
    rintro p ⟨h1, h2⟩ t ht
    have ht' : (Φ' (S.p' j)).Lim t (c.symm (c p)) := by rw [c.left_inv h1]; exact ht
    obtain ⟨h3, h4, h5⟩ := hP t _ h2 ht'
    rw [c.left_inv h1] at h5
    obtain ⟨h6, h7⟩ := (Φ' (S.p' j)).coords_lim p' hp'.1 _ (ball_subset_ball hρ1 (hball _ h2)) t ht'
    obtain ⟨x, hx, hx'⟩ := hvis _ _ h2 h7
    have hx'' := hx'.congr (t' := fun n => (S.φ n j).symm.φ (t n)) (h6.mono fun n k => by rw [((Φ' (S.p' j)).coords p' n).left_inv k])
    have h8 := S.seen _ _ x hx hx''
    refine hw (fun n => inc (Z n) (S.p j) ((S.φ n j).symm.φ (t n))) _ _ h4 h3 (h5.congr' ?_) fun g => (L'.tendsto_rd g hB'.isShape S.isShape' hΓ' (Or.inl ht)).congr' ?_
    · filter_upwards [h3, h4, h8] with n k1 k2 k3
      have := S.a_φ n _ k1 k3
      rw [S.φ_symm, k2] at this
      rw [this]; ring
    · filter_upwards [h8] with n k3
      have := S.rd_φ n g.1 _ k3
      rwa [S.φ_symm] at this
  obtain ⟨r, hr, halt⟩ := halt
  obtain ⟨q₂, hq₂, k3, k4⟩ := hex (min r 1) (lt_min hr one_pos)
  have h2 : (Φ' (S.p' j)).Lim (fun n => ((Φ' (S.p' j)).coords p' n).symm (c (S.lim j q₂))) (S.lim j q₂) := by
    have := (Φ' (S.p' j)).lim_coords p' hp'.1 _ (ball_subset_ball (min_le_right _ _) k4) _ tendsto_const_nhds
    rwa [← hc, c.left_inv k3] at this
  have h3 := S.lim_symm hq₂ h2
  rcases halt with ⟨h, hh⟩ | ⟨x, hx⟩
  · have h4 : (Φ (S.p j)).Lim (fun n => (S.φ n j).symm.φ (((Φ' (S.p' j)).coords p' n).symm 0)) (h 0) := (hh 0 (mem_ball_self hr)).2 _ tendsto_const_nhds
    obtain ⟨x, hx, hx'⟩ := hvis (fun _ => 0) 0 h0ball tendsto_const_nhds
    obtain rfl := near_unique h4 hx'
    have h5 : h 0 ∈ S.reg j := ⟨(Φ (S.p j)).lim_notMem h4, hx⟩
    refine ⟨h 0, h5, S.lim_eq h5 h4 ?_⟩
    simp only [S.φ_symm]
    exact (Φ' (S.p' j)).lim_coord_self hp'.1
  · exact absurd (hx _ (ball_subset_ball (min_le_left _ _) k4) _ tendsto_const_nhds) ((Φ (S.p j)).not_esc h3 x)

end VisSeq

end SFT
