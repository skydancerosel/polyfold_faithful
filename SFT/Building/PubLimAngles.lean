import SFT.Building.NeckPhase

/-!
# The angles at the interfaces

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.4, 7.3 and 10.2.  `B_n → B` in the sense of `PubLim`.  The rays with the directions `1` and `r` at an interface pair `x`, `x̄`
of `B` meet on the curve `Γ_n` of a glued neck.  Along them `u_n` is almost constant, so the direction of the coordinate is almost constant, and the direction of the parameter `c_n` converges to `r`.

* `PubLim.Setup.ray_values`: `u_n` is almost constant along the rays at a puncture.
* **`PubLim.Setup.glued_dir`**: the direction of `c_n` converges to the number of the angle of `B`.
* `tendsto_dir`: the direction along a curve into a point, in another coordinate.
* **`PubLim.Setup.unglued_dir`**: the number of the angle of `B_n` at an interface which is not glued converges to the number of the angle of `B`.
* **`PubLim.Setup.exists_dirs`**: both cases together.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General NodalSurface SmallDiskStructure SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

/-! ## 1. Curves into a point -/

section Curves

variable {T : Type} [TopologicalSpace T]

theorem isPreconnected_ray {f : ℝ → T} {y : T} {κ : ℝ} (hκ : 0 < κ) (hc : ContinuousOn f (Ioo 0 κ)) (hl : Tendsto f (𝓝[>] 0) (𝓝 y)) : IsPreconnected (f '' Ioo 0 κ ∪ {y}) := by
  have h1 : IsPreconnected (f '' Ioo 0 κ) := isPreconnected_Ioo.image f hc
  refine h1.subset_closure subset_union_left (union_subset subset_closure (singleton_subset_iff.2 ?_))
  exact mem_closure_of_tendsto hl (eventually_of_mem (Ioo_mem_nhdsGT hκ) fun _ h => mem_image_of_mem f h)

theorem RayLim.ray {f : ℂ → T} {q : Circle → T} (h : RayLim f q) (θ : Circle) : Tendsto (fun r : ℝ => f ((r : ℂ) * θ)) (𝓝[>] 0) (𝓝 (q θ)) :=
  (h θ).comp (tendsto_id.prodMk tendsto_const_nhds)

end Curves

theorem dirOf_pos {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) : dirOf ((ρ : ℂ) * z) = dirOf z := by
  have h1 : dirOf (ρ : ℂ) = 1 := by simpa using dirOf_mul hρ 1
  rw [dirOf_mul', h1, one_mul]

theorem expPolar_eq (p : ℝ × ℝ) : expPolar p = (Real.exp (-2 * Real.pi * p.1) : ℂ) * Circle.exp (-(2 * Real.pi) * p.2) := by
  conv_lhs => rw [dirOf_eq (expPolar p), GWMemoir.norm_expPolar, dirOf_expPolar, AddCircle.toCircle_apply_mk]
  congr 3; ring

/-- **The direction along a curve into a point, in another coordinate.** -/
theorem tendsto_dir {Z : NodedSurface} {ψ W : OpenPartialHomeomorph Z.S ℂ} {y : Z.S} (hψ : Z.IsHolChart ψ y) (hW : Z.IsHolChart W y) {f : ℝ → Z.S} (hf : Tendsto f (𝓝[>] 0) (𝓝 y)) (hne : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≠ y) {h : ℂ} (hh : ‖h‖ = 1)
    (hd : Tendsto (fun r => dirOf (ψ (f r))) (𝓝[>] 0) (𝓝 h)) {v : E2} {ρ : ℝ} (hρ : 0 < ρ) (hv : Z.dφ ψ y v = (ρ : ℂ) * h) : Tendsto (fun r => dirOf (W (f r))) (𝓝[>] 0) (𝓝 (dirOf (Z.dφ W y v))) := by
  have hψ0 : ψ.symm 0 = y := by rw [← hψ.2.1]; exact ψ.left_inv hψ.1
  set L : ℂ →L[ℝ] ℂ := (Z.dφ W y).comp (Z.vec ψ y) with hL
  have h1 : HasFDerivAt (fun z => W (ψ.symm z)) L 0 := by
    have a1 := hψ.hasMFDerivAt_symm hψ.1
    rw [hψ.2.1] at a1
    have a2 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) W (ψ.symm 0) (Z.dφ W y) := by rw [hψ0]; exact hW.hasMFDerivAt hW.1
    exact (a2.comp (0 : ℂ) a1).hasFDerivAt
  have hvL : Z.dφ W y v = (ρ : ℂ) * L h := by
    have a1 : v = Z.vec ψ y ((ρ : ℂ) * h) := by rw [← hv]; exact (hψ.vec_dφ hψ.1 v).symm
    have a2 : (ρ : ℂ) * h = ρ • h := by rw [Complex.real_smul]
    rw [a1, a2, map_smul, map_smul, Complex.real_smul]; rfl
  have hLh : L h ≠ 0 := fun h0 => by
    have a1 : Z.dφ W y v = 0 := by rw [hvL, h0, mul_zero]
    have a2 : v = 0 := hW.dφ_injective (a1.trans (map_zero _).symm)
    rw [a2, map_zero] at hv
    have a3 : h ≠ 0 := norm_ne_zero_iff.1 (by rw [hh]; exact one_ne_zero)
    exact mul_ne_zero (by exact_mod_cast hρ.ne') a3 hv.symm
  rw [hvL, dirOf_pos hρ]
  have hs : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ∈ ψ.source := hf.eventually (ψ.open_source.mem_nhds hψ.1)
  have hz : Tendsto (fun r => ψ (f r)) (𝓝[>] 0) (𝓝 0) := by
    have := (ψ.continuousAt hψ.1).tendsto.comp hf
    rwa [hψ.2.1] at this
  have hz0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ψ (f r) ≠ 0 := by
    filter_upwards [hs, hne] with r a1 a2 a3
    exact a2 (by rw [← ψ.left_inv a1, a3, hψ0])
  have h2 : Tendsto (fun r => ((‖ψ (f r)‖ : ℝ)⁻¹ : ℝ) • (W (f r) - L (ψ (f r)))) (𝓝[>] 0) (𝓝 0) := by
    have a1 := (hasFDerivAt_iff_tendsto.1 h1).comp hz
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine a1.congr' ?_
    filter_upwards [hs] with r a2
    simp only [comp_apply, sub_zero, hψ0, hW.2.1, ψ.left_inv a2]
    rw [norm_smul, norm_inv, norm_norm]
  have h3 : Tendsto (fun r => ((‖ψ (f r)‖ : ℝ)⁻¹ : ℝ) • W (f r)) (𝓝[>] 0) (𝓝 (L h)) := by
    have a1 := h2.add ((L.continuous.tendsto h).comp hd)
    rw [zero_add] at a1
    refine a1.congr' (Eventually.of_forall fun r => ?_)
    have a2 : dirOf (ψ (f r)) = ((‖ψ (f r)‖ : ℝ)⁻¹ : ℝ) • ψ (f r) := by rw [dirOf, Complex.real_smul, div_eq_inv_mul]; push_cast; rfl
    simp only [comp_apply]
    rw [a2, map_smul, ← smul_add, sub_add_cancel]
  refine ((continuousAt_dirOf hLh).tendsto.comp h3).congr' ?_
  filter_upwards [hz0] with r a1
  change dirOf (((‖ψ (f r)‖ : ℝ)⁻¹ : ℝ) • W (f r)) = _
  rw [Complex.real_smul]
  exact dirOf_pos (inv_pos.2 (norm_pos_iff.2 a1)) _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m} {J : H.CompatibleJ}
  {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))}

namespace PubLim

variable {P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale} {𝒰 : Ultrafilter ℕ}

/-- The point with the coordinate `r w` on the disc at `x`, moved by `φ_n`. -/
def rayPt (P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn) (𝒟 : SmallDiskStructure X) (n : ℕ) (x : General.nodalPts X) (w : Circle) (r : ℝ) : (Z n).S := P.φ n (𝒟.pt x ((r : ℂ) * w))

theorem norm_ray {r : ℝ} (hr : 0 ≤ r) (w : Circle) : ‖(r : ℂ) * w‖ = r := by rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

namespace Setup

variable (S : P.Setup J 𝒟 F l 𝒰) [T2Space Q] [CompactSpace Q]
include S

/-! ## 2. The rays -/

theorem ray_mem (n : ℕ) (x : General.nodalPts X) (w : Circle) {κ r : ℝ} (hr : r ∈ Ioo 0 κ) : rayPt P 𝒟 n x w r ∈ P.nb 𝒟 n x κ :=
  Or.inl ⟨_, ⟨by rw [norm_ray hr.1.le]; exact hr.1, by rw [norm_ray hr.1.le]; exact hr.2⟩, rfl⟩

theorem ray_continuousOn (n : ℕ) (x : General.nodalPts X) (w : Circle) {κ : ℝ} (hκ : κ ≤ 16) : ContinuousOn (rayPt P 𝒟 n x w) (Ioo 0 κ) := by
  intro r hr
  have hn : ‖(r : ℂ) * w‖ = r := norm_ray hr.1.le w
  have h1 : ContinuousAt (𝒟.pt x) ((r : ℂ) * w) := (𝒟.chart x).continuousAt_symm (S.w.target x (mem_closedBall_zero_iff.2 (by rw [hn]; linarith [hr.2])))
  have h2 : ContinuousAt (P.φ n) (𝒟.pt x ((r : ℂ) * w)) := ((S.map n).smooth _ (S.w.notMem_nodal (by rw [hn]; exact hr.1) (by rw [hn]; linarith [hr.2]))).continuousAt
  have h3 : ContinuousAt (fun r : ℝ => (r : ℂ) * w) r := by fun_prop
  exact (ContinuousAt.comp (g := P.φ n) (f := fun r : ℝ => 𝒟.pt x ((r : ℂ) * w)) h2 (ContinuousAt.comp (g := 𝒟.pt x) h1 h3)).continuousWithinAt

theorem ray_tendsto (n : ℕ) (x : General.nodalPts X) (w : Circle) : Tendsto (rayPt P 𝒟 n x w) (𝓝[>] 0) (𝓝 (PubMap.limC (P.gl n) (P.Γ n) (P.pt n) x w)) :=
  ((S.map n).rayLim S.w x).ray w

variable (hm : 2 ≤ m) (δ : WeightSequence J) (D : P.Deg 𝒟 F 𝒰) {A : ℝ} (hA : ∀ n, (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A)
  {N : ℕ} {Φ : Q → RN N} (hΦ : IsProperEmbedding E Φ)
include hm δ hΦ

/-- **The map `u_n` is almost constant along the rays at a puncture.** -/
theorem ray_values {x : General.nodalPts X} (hx : x.1 ∈ B.punct) (w : Circle) : ∃ q₀ : RN N, ∀ ρ, 0 < ρ → ∃ κ, 0 < κ ∧ ∀ᶠ n in 𝒰, ∀ r ∈ Ioo 0 κ, ‖Φ ((Bn n).u (rayPt P 𝒟 n x w r)) - q₀‖ ≤ ρ := by
  obtain ⟨b, hb⟩ := BuildingData.IsPubBuilding.exists_isSign hx
  obtain ⟨R, -, γ, -, hE⟩ := S.pub.exists_orbit hm δ hb (S.isHolChart_disc x)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  have hpi := Real.pi_pos
  set τ : ℝ := -t / (2 * Real.pi) with hτ
  have ht : -(2 * Real.pi) * τ = t := by rw [hτ]; field_simp
  refine ⟨Φ (γ.1 ((sgn b * R.1.k * τ : ℝ) : AddCircle (1 : ℝ))), fun ρ hρ => ?_⟩
  obtain ⟨σ, hσ⟩ := hE.exists_near hΦ.contMDiff (half_pos hρ)
  refine ⟨min 1 (Real.exp (-2 * Real.pi * σ)), lt_min one_pos (Real.exp_pos _), ?_⟩
  set f : Q → ℝ := fun q => ‖Φ q - Φ (γ.1 ((sgn b * R.1.k * τ : ℝ) : AddCircle (1 : ℝ)))‖ with hf
  have hfc : Continuous f := (hΦ.contMDiff.continuous.sub continuous_const).norm
  filter_upwards [S.le (P.u_lim f hfc (ρ / 2) (half_pos hρ))] with n h1 r hr
  have hn : ‖(r : ℂ) * Circle.exp t‖ = r := norm_ray hr.1.le _
  have hr1 : r ≤ 1 := hr.2.le.trans (min_le_left _ _)
  have h2 := h1 (𝒟.pt x ((r : ℂ) * Circle.exp t)) (S.w.notMem_nodal (by rw [hn]; exact hr.1) (by rw [hn]; linarith)) (S.notMem_punct (by rw [hn]; exact hr.1) (by rw [hn]; linarith))
  have h3 : expPolar (-Real.log r / (2 * Real.pi), τ) = (r : ℂ) * Circle.exp t := by
    rw [expPolar_eq, ht]; congr 1
    rw [show -2 * Real.pi * (-Real.log r / (2 * Real.pi)) = Real.log r by field_simp, Real.exp_log hr.1]
  have h4 : σ ≤ -Real.log r / (2 * Real.pi) := by
    have h5 := hr.2.trans_le (min_le_right _ _)
    rw [← Real.log_lt_iff_lt_exp hr.1] at h5
    rw [le_div_iff₀ (by positivity)]; linarith
  have h5 := hσ _ h4 τ
  have h6 : ‖Φ (B.u (𝒟.pt x ((r : ℂ) * Circle.exp t))) - Φ (γ.1 ((sgn b * R.1.k * τ : ℝ) : AddCircle (1 : ℝ)))‖ ≤ ρ / 2 := by rw [← h3]; exact h5
  have h7 := (abs_le.1 h2).2
  simp only [hf] at h7
  show ‖Φ ((Bn n).u (P.φ n (𝒟.pt x ((r : ℂ) * Circle.exp t)))) - _‖ ≤ ρ
  linarith

/-- The values at the end of a ray. -/
theorem ray_value_end (n : ℕ) {x : General.nodalPts X} {w : Circle} {y : (Z n).S} (hy : PubMap.limC (P.gl n) (P.Γ n) (P.pt n) x w = y) (hyp : y ∉ (Bn n).punct) {κ ρ : ℝ} (hκ : 0 < κ) {q₀ : RN N}
    (h : ∀ r ∈ Ioo 0 κ, ‖Φ ((Bn n).u (rayPt P 𝒟 n x w r)) - q₀‖ ≤ ρ) : ‖Φ ((Bn n).u y) - q₀‖ ≤ ρ := by
  have h1 : Tendsto (fun r => ‖Φ ((Bn n).u (rayPt P 𝒟 n x w r)) - q₀‖) (𝓝[>] 0) (𝓝 ‖Φ ((Bn n).u y) - q₀‖) := by
    have h2 : Tendsto (fun r => (Bn n).u (rayPt P 𝒟 n x w r)) (𝓝[>] 0) (𝓝 ((Bn n).u y)) := ((S.pub_n n).smooth_u y hyp).continuousAt.tendsto.comp (hy ▸ S.ray_tendsto n x w)
    exact (((hΦ.contMDiff.continuous.tendsto _).comp h2).sub_const q₀).norm
  exact le_of_tendsto h1 (eventually_of_mem (Ioo_mem_nhdsGT hκ) h)

include D hA

/-! ## 3. A glued neck -/

/-- The coordinate at a point of a ray. -/
theorem ray_dir (x : General.nodalPts X) (w : Circle) {r : ℝ} (hr : r ∈ Ioo 0 1) : (∀ᶠ n in 𝒰, rayPt P 𝒟 n x w r ∈ (D.inp.W x n).source ∧ D.inp.W x n (rayPt P 𝒟 n x w r) ≠ 0) ∧
    Tendsto (fun n => dirOf (D.inp.W x n (rayPt P 𝒟 n x w r))) 𝒰 (𝓝 (w : ℂ)) := by
  have hn : ‖(r : ℂ) * w‖ = r := norm_ray hr.1.le w
  have h0 : (r : ℂ) * w ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact hr.1)
  obtain ⟨h1, h2⟩ := (D.neck x).side.app_seq h0 (by rw [hn]; exact hr.2) (tendsto_const_nhds (f := (𝒰 : Filter ℕ)))
  have h2 : Tendsto (fun n => D.inp.W x n (rayPt P 𝒟 n x w r)) 𝒰 (𝓝 ((r : ℂ) * w)) := h2
  refine ⟨h1.and (h2.eventually (isOpen_ne.mem_nhds h0)), ?_⟩
  have h3 := (continuousAt_dirOf h0).tendsto.comp h2
  rwa [dirOf_mul hr.1] at h3

/-- **The direction of the parameters of a glued neck** converges to the number of the matching of the circles. -/
theorem glued_dir {x : General.nodalPts X} (hx : x.1 ∈ B.punct) (hgl : ∀ᶠ n in 𝒰, P.gl n x.1 (partner x).1 ∧ D.inp.c x n ≠ 0) : Tendsto (fun n => dirOf (D.inp.c x n)) 𝒰 (𝓝 (P.r x.1 (partner x).1 : ℂ)) := by
  set w : Circle := P.r x.1 (partner x).1 with hw
  have hx' : (partner x).1 ∈ B.punct := by
    rcases S.iface_of_mem_punct hx with h | h
    · exact Or.inr (Or.inr ⟨_, h⟩)
    · exact Or.inl (Or.inr ⟨_, h⟩)
  obtain ⟨b, hb⟩ := BuildingData.IsPubBuilding.exists_isSign hx
  obtain ⟨R, hR, γ, hγ, hE⟩ := S.pub.exists_orbit hm δ hb (S.isHolChart_disc x)
  obtain ⟨q₀, hq₀⟩ := S.ray_values hm δ hΦ hx 1
  obtain ⟨q₁, hq₁⟩ := S.ray_values hm δ hΦ hx' w
  have C := D.neck x
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨κ₀, ρ, hκ₀, hκ₀4, hρ, hosc⟩ := S.dir_osc hm δ D hA hb hR hγ hE hΦ (show 0 < η / 3 by positivity)
  obtain ⟨κ₁, hκ₁, h1⟩ := hq₀ (ρ / 3) (by positivity)
  obtain ⟨κ₂, hκ₂, h2⟩ := hq₁ (ρ / 3) (by positivity)
  set κ := min κ₀ (min κ₁ κ₂) with hκdef
  have hκ : 0 < κ := lt_min hκ₀ (lt_min hκ₁ hκ₂)
  have hκ0 : κ ≤ κ₀ := min_le_left _ _
  have hκ1 : κ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ κ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hr : κ / 2 ∈ Ioo 0 κ := ⟨half_pos hκ, half_lt_self hκ⟩
  have hr1 : κ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hκ, by linarith⟩
  obtain ⟨d1, d2⟩ := S.ray_dir hm δ D hA hΦ x 1 hr1
  obtain ⟨e1, e2⟩ := S.ray_dir hm δ D hA hΦ (partner x) w hr1
  filter_upwards [hosc, h1, h2, hgl, d1, Metric.tendsto_nhds.1 d2 (η / 3) (by positivity), e1, Metric.tendsto_nhds.1 e2 (η / 3) (by positivity), C.side.sub _ hκ₀ hκ₀4, C.side.target, C.side'.target, C.symm'] with n a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  -- the point where the two rays meet
  set y := P.Γ n x.1 (partner x).1 1 with hy
  have hy1 : PubMap.limC (P.gl n) (P.Γ n) (P.pt n) x 1 = y := congrFun (PubMap.limC_of (gl := P.gl n) (Γ := P.Γ n) (pt := P.pt n) a4.1) 1
  have hy2 : PubMap.limC (P.gl n) (P.Γ n) (P.pt n) (partner x) w = y := by rw [(S.map n).limC_partner a4.1]; simp only [← hw, mul_inv_cancel]; rfl
  have hynb : y ∈ P.nb 𝒟 n x κ₀ := Or.inr (Or.inl ⟨1, hy1⟩)
  have hyp : y ∉ (Bn n).punct := fun h => (S.punct_nbhd n (by linarith) hynb (Or.inl h)).1 a4.1
  have hv1 := S.ray_value_end hm δ hΦ n hy1 hyp hκ₁ a2
  have hv2 := S.ray_value_end hm δ hΦ n hy2 hyp hκ₂ a3
  set T : Set (Z n).S := (rayPt P 𝒟 n x 1 '' Ioo 0 κ ∪ {y}) ∪ (rayPt P 𝒟 n (partner x) w '' Ioo 0 κ ∪ {y}) with hT
  have hTc : IsPreconnected T := IsPreconnected.union y (Or.inr rfl) (Or.inr rfl)
    (isPreconnected_ray hκ (S.ray_continuousOn n x 1 (by linarith)) (hy1 ▸ S.ray_tendsto n x 1)) (isPreconnected_ray hκ (S.ray_continuousOn n (partner x) w (by linarith)) (hy2 ▸ S.ray_tendsto n (partner x) w))
  have hTn : T ⊆ P.nb 𝒟 n x κ₀ := by
    rintro t ((⟨r, hr, rfl⟩ | rfl) | (⟨r, hr, rfl⟩ | rfl))
    · exact PubMap.nbhd_mono hκ0 (S.ray_mem n x 1 hr)
    · exact hynb
    · have := S.ray_mem n (partner x) w hr
      rw [nb, (S.map n).nbhd_partner a4.1] at this
      exact PubMap.nbhd_mono hκ0 this
    · exact hynb
  have hT0 : ∀ t ∈ T, D.inp.W x n t ≠ 0 := fun t ht h => by
    have h3 := (a9 t (hTn ht)).2.2.resolve_left a4.2
    rw [h, norm_zero, mul_zero] at h3
    exact absurd h3 (norm_nonneg _).not_gt
  have hTv : ∃ q, ∀ t ∈ T, ‖Φ ((Bn n).u t) - q‖ ≤ ρ := by
    have key : ∀ q, ‖q - q₁‖ ≤ ρ / 3 → ‖q - q₀‖ ≤ ρ := fun q hq => by
      have h3 : q - q₀ = (q - q₁) - (Φ ((Bn n).u y) - q₁) + (Φ ((Bn n).u y) - q₀) := by abel
      rw [h3]
      linarith [norm_add_le ((q - q₁) - (Φ ((Bn n).u y) - q₁)) (Φ ((Bn n).u y) - q₀), norm_sub_le (q - q₁) (Φ ((Bn n).u y) - q₁)]
    refine ⟨q₀, ?_⟩
    rintro t ((⟨r, hr, rfl⟩ | rfl) | (⟨r, hr, rfl⟩ | rfl))
    · exact (a2 r ⟨hr.1, hr.2.trans_le hκ1⟩).trans (by linarith)
    · exact hv1.trans (by linarith)
    · exact key _ (a3 r ⟨hr.1, hr.2.trans_le hκ2⟩)
    · exact hv1.trans (by linarith)
  have hosc' := a1 T hTn hTc hT0 hTv _ (Or.inr (Or.inl ⟨_, hr, rfl⟩)) _ (Or.inl (Or.inl ⟨_, hr, rfl⟩))
  -- the parameter is the product of the two coordinates
  set z := D.inp.W (partner x) n (rayPt P 𝒟 n (partner x) w (κ / 2)) with hz
  have hzt : z ∈ neckTarget (D.inp.c x n) := by rw [← a11]; exact (D.inp.W (partner x) n).map_source a7.1
  have hzc := hzt.2.resolve_left a4.2
  have hc : D.inp.c x n = D.inp.W x n (rayPt P 𝒟 n (partner x) w (κ / 2)) * z := by
    have h3 : (D.inp.W x n).symm (D.inp.c x n / z) = rayPt P 𝒟 n (partner x) w (κ / 2) := by
      rw [← a12 a4.2 z hzc hzt.1]; exact (D.inp.W (partner x) n).left_inv a7.1
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 a7.2
    have h4 : D.inp.c x n / z ∈ (D.inp.W x n).target := by
      rw [a10]
      refine ⟨by rw [norm_div, div_lt_one hz0]; exact hzc, Or.inr ?_⟩
      rw [norm_div, lt_div_iff₀ hz0]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 a4.2) hzt.1
    rw [← h3, (D.inp.W x n).right_inv h4, div_mul_cancel₀ _ a7.2]
  rw [hc, dirOf_mul', dist_eq_norm]
  rw [dist_eq_norm] at a6 a8
  have hz1 := norm_dirOf a7.2
  have h5 : dirOf (D.inp.W x n (rayPt P 𝒟 n (partner x) w (κ / 2))) * dirOf z - (w : ℂ) = (dirOf (D.inp.W x n (rayPt P 𝒟 n (partner x) w (κ / 2))) - dirOf (D.inp.W x n (rayPt P 𝒟 n x 1 (κ / 2)))) * dirOf z +
      (dirOf (D.inp.W x n (rayPt P 𝒟 n x 1 (κ / 2))) - ((1 : Circle) : ℂ)) * dirOf z + (dirOf z - w) := by rw [Circle.coe_one]; ring
  rw [h5]
  refine (norm_add₃_le).trans_lt ?_
  rw [norm_mul, norm_mul, hz1, mul_one, mul_one]
  linarith

/-! ## 4. An interface which is not glued -/

/-- **One side**: a vector at the nodal point of `B_n` in the direction which corresponds to `w` has almost the direction `w` in the coordinate of the neck. -/
theorem side_dir {x : General.nodalPts X} (hx : x.1 ∈ B.punct) (hc : ∀ n, D.inp.c x n = 0) (hgl : ∀ᶠ n in 𝒰, ¬ P.gl n x.1 (partner x).1 ∧ (D.inp.W x n).symm 0 = P.pt n x.1) (w : Circle) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in 𝒰, ∀ (ψ : OpenPartialHomeomorph (Z n).S ℂ) (h : Circle ≃ₜ Circle), SideAt (X := NodedSurface.ofNodal X) (Z := NodedSurface.ofNodal (Z n)) (P.χ x.1) (P.φ n) (P.pt n x.1) ψ h → ∀ (v : E2) (ρ : ℝ), 0 < ρ →
      (NodedSurface.ofNodal (Z n)).dφ ψ (P.pt n x.1) v = (ρ : ℂ) * h w → ‖dirOf ((NodedSurface.ofNodal (Z n)).dφ (D.inp.W x n) (P.pt n x.1) v) - w‖ ≤ η := by
  obtain ⟨b, hb⟩ := BuildingData.IsPubBuilding.exists_isSign hx
  obtain ⟨R, hR, γ, hγ, hE⟩ := S.pub.exists_orbit hm δ hb (S.isHolChart_disc x)
  obtain ⟨q₀, hq₀⟩ := S.ray_values hm δ hΦ hx w
  have C := D.neck x
  obtain ⟨κ₀, ρ, hκ₀, hκ₀4, hρ, hosc⟩ := S.dir_osc hm δ D hA hb hR hγ hE hΦ (half_pos hη)
  obtain ⟨κ₁, hκ₁, h1⟩ := hq₀ ρ hρ
  set κ := min κ₀ κ₁ with hκdef
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  have hκ0 : κ ≤ κ₀ := min_le_left _ _
  have hr : κ / 2 ∈ Ioo 0 κ := ⟨half_pos hκ, half_lt_self hκ⟩
  obtain ⟨d1, d2⟩ := S.ray_dir hm δ D hA hΦ x w (r := κ / 2) ⟨half_pos hκ, by linarith⟩
  filter_upwards [hosc, h1, hgl, Metric.tendsto_nhds.1 d2 (η / 2) (half_pos hη), C.side.hol, C.side.target, C.side.sub _ hκ₀ hκ₀4] with n a1 a2 a3 a4 a5 a6 a7 ψ h hs v ρ' hρ' hv
  have h0 : (0 : ℂ) ∈ (D.inp.W x n).target := by rw [a6, hc n]; exact ⟨by simp, Or.inl rfl⟩
  have hW : (NodedSurface.ofNodal (Z n)).IsHolChart (D.inp.W x n) (P.pt n x.1) := by
    rw [← a3.2]; exact P1soHolChart.isHolChart a5 ((D.inp.W x n).map_target h0) ((D.inp.W x n).right_inv h0)
  have hne : ∀ r ∈ Ioo 0 κ, rayPt P 𝒟 n x w r ≠ P.pt n x.1 := fun r hr => (S.map n).ne_pt a3.1 (S.w.notMem_nodal (by rw [norm_ray hr.1.le]; exact hr.1) (by rw [norm_ray hr.1.le]; linarith [hr.2]))
  have hf : Tendsto (rayPt P 𝒟 n x w) (𝓝[>] 0) (𝓝 (P.pt n x.1)) := by
    exact Eq.subst (motive := fun y => Tendsto (rayPt P 𝒟 n x w) (𝓝[>] 0) (𝓝 y)) (congrFun (PubMap.limC_of_not (gl := P.gl n) (Γ := P.Γ n) (pt := P.pt n) a3.1) w) (S.ray_tendsto n x w)
  have hd : Tendsto (fun r => dirOf (ψ (rayPt P 𝒟 n x w r))) (𝓝[>] 0) (𝓝 (h w : ℂ)) := by
    have h3 := (hs.dir.scale l.pos).ray w
    refine h3.congr fun r => ?_
    rw [rayPt, S.w.pt_eq]; rfl
  have h4 := tendsto_dir hs.hol hW hf (eventually_of_mem (Ioo_mem_nhdsGT hκ) hne) (Circle.norm_coe _) hd hρ' hv
  have hT := a1 (rayPt P 𝒟 n x w '' Ioo 0 κ) (image_subset_iff.2 fun r hr => PubMap.nbhd_mono hκ0 (S.ray_mem n x w hr)) (isPreconnected_Ioo.image _ (S.ray_continuousOn n x w (by linarith))) ?_
    ⟨q₀, by rintro _ ⟨r, hr, rfl⟩; exact a2 r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩⟩
  · refine le_of_tendsto (h4.sub_const (w : ℂ)).norm (eventually_of_mem (Ioo_mem_nhdsGT hκ) fun r hr' => ?_)
    have h5 := hT _ ⟨r, hr', rfl⟩ _ ⟨_, hr, rfl⟩
    rw [dist_eq_norm] at a4
    have h6 := norm_sub_le_norm_sub_add_norm_sub (dirOf (D.inp.W x n (rayPt P 𝒟 n x w r))) (dirOf (D.inp.W x n (rayPt P 𝒟 n x w (κ / 2)))) (w : ℂ)
    change ‖dirOf (D.inp.W x n (rayPt P 𝒟 n x w r)) - (w : ℂ)‖ ≤ η
    linarith
  · rintro _ ⟨r, hr, rfl⟩ h5
    have h6 := (a7 _ (PubMap.nbhd_mono hκ0 (S.ray_mem n x w hr))).1
    refine hne r hr ?_
    rw [← a3.2, ← h5, (D.inp.W x n).left_inv h6]

/-- **The angles at an interface which is not glued** converge to the angle of `B`. -/
theorem unglued_dir {x : General.nodalPts X} (hi : B.IsIface x.1 (partner x).1) (hc : ∀ n, D.inp.c x n = 0)
    (hgl : ∀ᶠ n in 𝒰, ¬ P.gl n x.1 (partner x).1 ∧ (D.inp.W x n).symm 0 = P.pt n x.1 ∧ (D.inp.W (partner x) n).symm 0 = P.pt n (partner x).1) (hg : P.g (B.floor x.1 + 1) ≠ P.g (B.floor x.1)) :
    ∃ rn : ℕ → Circle, (∀ᶠ n in 𝒰, AngleNum (NodedSurface.ofNodal (Z n)) ((Bn n).angle (P.pt n x.1) (P.pt n (partner x).1)) (D.inp.W x n) (D.inp.W (partner x) n) (P.pt n x.1) (P.pt n (partner x).1) (rn n)) ∧
      Tendsto (fun n => (rn n : ℂ)) 𝒰 (𝓝 (P.r x.1 (partner x).1 : ℂ)) := by
  classical
  have hx : x.1 ∈ B.punct := Or.inl (Or.inr ⟨_, hi⟩)
  have hx' : (partner x).1 ∈ B.punct := Or.inr (Or.inr ⟨_, hi⟩)
  have C := D.neck x
  have hc' : ∀ n, D.inp.c (partner x) n = 0 := fun n => by rw [D.inp.c_partner]; exact hc n
  have hgl' : ∀ᶠ n in 𝒰, ¬ P.gl n (partner x).1 (partner (partner x)).1 ∧ (D.inp.W (partner x) n).symm 0 = P.pt n (partner x).1 := hgl.mono fun n hn =>
    ⟨by rw [partner_partner]; exact fun h' => hn.1 ((S.map n).gl_symm _ _ h'), hn.2.2⟩
  have hifn : ∀ᶠ n in 𝒰, (Bn n).IsIface (P.pt n x.1) (P.pt n (partner x).1) := by
    filter_upwards [hgl, hgl'] with n a1 a2
    refine ⟨((S.map n).nodes_iff _).2 ⟨_, _, pair_mem x, a1.1, rfl⟩, ?_⟩
    rw [(S.map n).floor_pt S.w (S.floor_eq n) S.pub.floor_const (S.pub_n n).floor_const a1.1, (S.map n).floor_pt S.w (S.floor_eq n) S.pub.floor_const (S.pub_n n).floor_const a2.1, hi.2]
    exact (P.g_succ _ (by have := S.pub.floor_le (partner x).1; rw [hi.2] at this; omega)).resolve_left hg
  have hW : ∀ᶠ n in 𝒰, (NodedSurface.ofNodal (Z n)).IsHolChart (D.inp.W x n) (P.pt n x.1) ∧ (NodedSurface.ofNodal (Z n)).IsHolChart (D.inp.W (partner x) n) (P.pt n (partner x).1) := by
    filter_upwards [hgl, C.side.hol, C.side.target, C.side'.hol, C.side'.target] with n a1 a2 a3 a4 a5
    have h0 : (0 : ℂ) ∈ neckTarget (D.inp.c x n) := by rw [hc n]; exact ⟨by simp, Or.inl rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← a1.2.1]; exact P1soHolChart.isHolChart a2 ((D.inp.W x n).map_target (by rw [a3]; exact h0)) ((D.inp.W x n).right_inv (by rw [a3]; exact h0))
    · rw [← a1.2.2]; exact P1soHolChart.isHolChart a4 ((D.inp.W (partner x) n).map_target (by rw [a5]; exact h0)) ((D.inp.W (partner x) n).right_inv (by rw [a5]; exact h0))
  have hex : ∀ n, ∃ rn : Circle, ((Bn n).IsIface (P.pt n x.1) (P.pt n (partner x).1) ∧ (NodedSurface.ofNodal (Z n)).IsHolChart (D.inp.W x n) (P.pt n x.1) ∧ (NodedSurface.ofNodal (Z n)).IsHolChart (D.inp.W (partner x) n) (P.pt n (partner x).1)) →
      AngleNum (NodedSurface.ofNodal (Z n)) ((Bn n).angle (P.pt n x.1) (P.pt n (partner x).1)) (D.inp.W x n) (D.inp.W (partner x) n) (P.pt n x.1) (P.pt n (partner x).1) rn := fun n => by
    by_cases h : (Bn n).IsIface (P.pt n x.1) (P.pt n (partner x).1) ∧ (NodedSurface.ofNodal (Z n)).IsHolChart (D.inp.W x n) (P.pt n x.1) ∧ (NodedSurface.ofNodal (Z n)).IsHolChart (D.inp.W (partner x) n) (P.pt n (partner x).1)
    · obtain ⟨rn, h1⟩ := exists_angleNum ((S.pub_n n).angle_iface _ _ h.1) h.2.1 h.2.2
      exact ⟨rn, fun _ => h1⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose rn hrn using hex
  have hrn' := (hifn.and hW).mono fun n hn => hrn n hn
  refine ⟨rn, hrn', Metric.tendsto_nhds.2 fun η hη => ?_⟩
  filter_upwards [hrn', hifn, hgl, hW, S.side_dir hm δ D hA hΦ hx hc (hgl.mono fun n hn => ⟨hn.1, hn.2.1⟩) 1 (show 0 < η / 3 by positivity), S.side_dir hm δ D hA hΦ hx' hc' hgl' (P.r x.1 (partner x).1) (show 0 < η / 3 by positivity)] with n a1 a2 a3 a4 a5 a6
  obtain ⟨ψ, ψ', h, h', h1, h2, h3⟩ := (S.map n).node _ _ (pair_mem x) a3.1
  have hv := h1.hol.dφ_vec h1.hol.1 (h 1 : ℂ)
  have hv' := h2.hol.dφ_vec h2.hol.1 (h' (P.r x.1 (partner x).1) : ℂ)
  have h4 := h3 a2 1 _ _ ⟨1, one_pos, by rw [Complex.ofReal_one, one_mul]; exact hv⟩ ⟨1, one_pos, by rw [Complex.ofReal_one, one_mul, inv_one, mul_one]; exact hv'⟩
  obtain ⟨ρ, hρ, h5⟩ := (a1 _ _).1 h4
  have b1 := a5 ψ h h1 _ 1 one_pos (by rw [Complex.ofReal_one, one_mul]; exact hv)
  have b2 := a6 ψ' h' h2 _ 1 one_pos (by rw [Complex.ofReal_one, one_mul]; exact hv')
  have h6 := congrArg dirOf h5
  rw [dirOf_mul', dirOf_mul hρ] at h6
  set z := (NodedSurface.ofNodal (Z n)).dφ (D.inp.W x n) (P.pt n x.1) ((NodedSurface.ofNodal (Z n)).vec ψ (P.pt n x.1) (h 1 : ℂ))
  set z' := (NodedSurface.ofNodal (Z n)).dφ (D.inp.W (partner x) n) (P.pt n (partner x).1) ((NodedSurface.ofNodal (Z n)).vec ψ' (P.pt n (partner x).1) (h' (P.r x.1 (partner x).1) : ℂ))
  have hz' : z' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h5
    exact mul_ne_zero (by exact_mod_cast hρ.ne') (Circle.coe_ne_zero _) h5.symm
  rw [dist_eq_norm, ← h6]
  have h7 : dirOf z * dirOf z' - (P.r x.1 (partner x).1 : ℂ) = (dirOf z - ((1 : Circle) : ℂ)) * dirOf z' + (dirOf z' - P.r x.1 (partner x).1) := by rw [Circle.coe_one]; ring
  rw [h7]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul, norm_dirOf hz', mul_one]
  linarith

/-! ## 5. Both cases -/

/-- **The angles of `B_n` converge to the angle of `B`** at an interface pair, glued or not. -/
theorem exists_dirs {x : General.nodalPts X} (hi : B.IsIface x.1 (partner x).1) : ∃ rn : ℕ → ℂ, (∀ n, ‖rn n‖ = 1) ∧ Tendsto rn 𝒰 (𝓝 (P.r x.1 (partner x).1 : ℂ)) ∧ (∀ᶠ n in 𝒰, D.inp.c x n = ‖D.inp.c x n‖ * rn n) ∧
    ∀ᶠ n in 𝒰, D.inp.c x n = 0 → ∀ v w : E2, (v, w) ∈ (Bn n).angle ((D.inp.W x n).symm 0) ((D.inp.W (partner x) n).symm 0) ↔
      ∃ ρ : ℝ, 0 < ρ ∧ (NodedSurface.ofNodal (Z n)).dφ (D.inp.W x n) ((D.inp.W x n).symm 0) v * (NodedSurface.ofNodal (Z n)).dφ (D.inp.W (partner x) n) ((D.inp.W (partner x) n).symm 0) w = (ρ : ℂ) * rn n := by
  classical
  have hx : x.1 ∈ B.punct := Or.inl (Or.inr ⟨_, hi⟩)
  rcases (D.neck x).glued with hgl | ⟨hgl, hc⟩
  · refine ⟨fun n => if D.inp.c x n = 0 then 1 else dirOf (D.inp.c x n), fun n => ?_, ?_, ?_, hgl.mono fun n hn h => absurd h hn.2⟩
    · dsimp only
      split_ifs with h
      · exact norm_one
      · exact norm_dirOf h
    · exact (S.glued_dir hm δ D hA hΦ hx hgl).congr' (hgl.mono fun n hn => (if_neg hn.2).symm)
    · filter_upwards [hgl] with n hn
      rw [if_neg hn.2]; exact dirOf_eq _
  · have hg : P.g (B.floor x.1 + 1) ≠ P.g (B.floor x.1) := fun h => by
      obtain ⟨n, a1, a2⟩ := ((S.glue hm δ D hA hi h).and hgl).exists
      exact a2.1 a1.1
    obtain ⟨rn, h1, h2⟩ := S.unglued_dir hm δ D hA hΦ hi hc hgl hg
    refine ⟨fun n => rn n, fun n => Circle.norm_coe _, h2, Eventually.of_forall fun n => by rw [hc n, norm_zero, Complex.ofReal_zero, zero_mul], ?_⟩
    filter_upwards [h1, hgl] with n a1 a2 _ v w
    rw [a2.2.1, a2.2.2]; exact a1 v w

end Setup

end PubLim

end SFT
