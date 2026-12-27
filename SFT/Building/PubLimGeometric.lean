import SFT.Building.PubLimAngles
import SFT.Building.CompactnessHypothesis

/-!
# From the published convergence to `ConvergesTo`

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.5, 7.3 and 10.1.  `PubLim` is the convergence of the maps with diffeomorphisms of the domains off the nodal points,
`Building.ConvergesTo` is the convergence with holomorphic coordinates on the necks.

* `exists_wideDisks`: discs at the nodal points in multiples of given coordinates.
* `sigmaUnit`: the disjoint union with one summand.
* **`PubLim.Setup.geometricLim`**, **`PubLim.Setup.angleLim`**: the two parts of `ConvergesTo`.
* **`PubLim.convergesTo`**: after finitely many terms are left out, `PubLim` gives `ConvergesTo`, for buildings with bounded area.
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

/-! ## 1. The discs -/

theorem exists_scl {X : NodalSurface 0} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hx : x ∈ φ.source) (h0 : φ x = 0) {N : Set X.S} (hN : N ∈ 𝓝 x) :
    ∃ l₀ : ℝ, ∀ l : SphereScale, l₀ ≤ l.1 → closedBall 0 16 ⊆ (scl l φ).target ∧ ∀ z : ℂ, ‖z‖ ≤ 16 → (scl l φ).symm z ∈ N := by
  have h1 : φ.target ∩ φ.symm ⁻¹' N ∈ 𝓝 (0 : ℂ) := by
    have h2 : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hx
    refine inter_mem (φ.open_target.mem_nhds h2) ((φ.continuousAt_symm h2).preimage_mem_nhds ?_)
    rwa [← h0, φ.left_inv hx]
  obtain ⟨ε, hε, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨17 / ε, fun l hl => ?_⟩
  have h3 : ∀ z : ℂ, ‖z‖ ≤ 16 → z / l.1 ∈ φ.target ∩ φ.symm ⁻¹' N := fun z hz => h2 (by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg l.pos.le, div_lt_iff₀ l.pos]
    rw [div_le_iff₀ hε] at hl
    linarith)
  exact ⟨fun z hz => mem_scl_target (h3 z (mem_closedBall_zero_iff.1 hz)).1, fun z hz => by rw [scl_symm]; exact (h3 z hz).2⟩

theorem holChart_ofNodal {X : NodalSurface 0} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (h : (NodedSurface.ofNodal X).IsHolChart φ x) : HolChart X.j φ := by
  have : Nonempty (NodedSurface.ofNodal X).S := ⟨x⟩
  exact ⟨h.holChart.smooth, h.holChart.smooth_symm, h.holChart.holo⟩

/-- **Discs at the nodal points in multiples of given coordinates**, which avoid a finite set. -/
theorem exists_wideDisks {X : NodalSurface 0} {χ : X.S → OpenPartialHomeomorph X.S ℂ} (hχ : ∀ x ∈ General.nodalPts X, (NodedSurface.ofNodal X).IsHolChart (χ x) x) {F : Set X.S} (hF : F.Finite) (hFn : Disjoint F (General.nodalPts X)) :
    ∃ (𝒟 : SmallDiskStructure X) (l : SphereScale), WideDisks χ 𝒟 F l := by
  have hfin : (General.nodalPts X).Finite := (NodedSurface.ofNodal X).finite_nodalPts
  have := hfin.to_subtype
  obtain ⟨U, hU, hd⟩ := hfin.t2_separation
  have hN : ∀ x : General.nodalPts X, U x.1 ∩ Fᶜ ∈ 𝓝 x.1 := fun x => inter_mem ((hU x.1).2.mem_nhds (hU x.1).1) (hF.isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 hFn h x.2)
  choose L hL using fun x : General.nodalPts X => exists_scl (hχ x.1 x.2).1 (hχ x.1 x.2).2.1 (hN x)
  obtain ⟨M, hM⟩ := Finite.exists_le L
  let l : SphereScale := ⟨max 2 M, le_max_left _ _⟩
  have h1 := fun x => hL x l ((hM x).trans (le_max_right _ _))
  have hdis : ∀ x y : General.nodalPts X, ∀ z w : ℂ, ‖z‖ ≤ 16 → ‖w‖ ≤ 16 → (scl l (χ x.1)).symm z = (scl l (χ y.1)).symm w → x = y := fun x y z w hz hw h => by
    by_contra hxy
    refine disjoint_left.1 (hd x.2 y.2 fun h => hxy (Subtype.ext h)) ((h1 x).2 z hz).1 ?_
    rw [h]; exact ((h1 y).2 w hw).1
  refine ⟨{ chart := fun x => scl l (χ x.1)
            hol := fun x => ?_
            mem := fun x => by rw [scl_source]; exact (hχ x.1 x.2).1
            zero := fun x => (congrArg ((l.1 : ℂ) * ·) (hχ x.1 x.2).2.1).trans (mul_zero _)
            target := fun x => (closedBall_subset_closedBall (by norm_num)).trans (h1 x).1
            disjoint := fun x y hxy => ?_
            marked := fun x i => i.elim0 }, l, fun x => rfl, fun x => (h1 x).1, hdis, fun x z hz => ((h1 x).2 z hz).2⟩
  · have h2 := holChart_scl_chart (holChart_ofNodal (hχ x.1 x.2)) l
    exact ⟨h2.smooth, h2.smooth_symm, h2.holo⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    exact hxy (hdis x y z w ((mem_closedBall_zero_iff.1 hz).trans (by norm_num)) ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) h.symm)

/-! ## 2. One summand -/

theorem map_snd_mk (X : NodalSurface 0) (q : Sym2 X.S) : Sym2.map (fun p : Σ _ : Unit, X.S => p.2) (Sym2.map (Sigma.mk ()) q) = q := by
  induction q; rfl

/-- **The disjoint union with one summand.** -/
def sigmaUnit (X : NodalSurface 0) : (NodedSurface.sigma fun _ : Unit => X).Iso (NodedSurface.ofNodal X) where
  φ :=
    { toFun := fun p => p.2
      invFun := fun x => ⟨(), x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := (contMDiff_sigma_iff (M := fun _ : Unit => X.S)).2 fun _ => contMDiff_id
      contMDiff_invFun := contMDiff_sigmaMk (M := fun _ : Unit => X.S) (J₀ := 𝓘(ℝ, E2)) () }
  holo x := by
    have h : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun p : Σ _ : Unit, X.S => p.2) x : E2 →L[ℝ] E2) = ContinuousLinearMap.id ℝ E2 :=
      (mfderiv_sigma (M := fun _ : Unit => X.S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) (fun p : Σ _ : Unit, X.S => p.2) x.1 x.2).trans mfderiv_id
    ext1 v
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L (X.j.J x.2 v)) h).trans (congrArg (fun L : E2 →L[ℝ] E2 => X.j.J x.2 (L v)) h).symm
  nodes := by
    ext p
    constructor
    · rintro ⟨_, ⟨c, q, hq, rfl⟩, rfl⟩
      exact (congrArg (· ∈ X.nodes) (map_snd_mk X q)).mpr hq
    · exact fun hp => ⟨_, ⟨(), p, hp, rfl⟩, map_snd_mk X p⟩

theorem sigmaUnit_D (X : NodalSurface 0) (p : (NodedSurface.sigma fun _ : Unit => X).S) : (sigmaUnit X).D p = ContinuousLinearMap.id ℝ E2 :=
  (mfderiv_sigma (M := fun _ : Unit => X.S) (J₀ := 𝓘(ℝ, E2)) (J₁ := 𝓘(ℝ, E2)) (fun p : Σ _ : Unit, X.S => p.2) p.1 p.2).trans mfderiv_id

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {H : StableHamiltonian E Q m} {J : H.CompatibleJ}
  {X : NodalSurface 0} {Z : ℕ → NodalSurface 0} {B : BuildingData H (NodedSurface.ofNodal X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Z n))}

/-- The data on the disjoint union with one summand. -/
abbrev BuildingData.one (B : BuildingData H (NodedSurface.ofNodal X)) : BuildingData H (NodedSurface.sigma fun _ : Unit => X) := B.pull (sigmaUnit X)

namespace BuildingData

theorem one_punct {x : X.S} : (⟨(), x⟩ : (NodedSurface.sigma fun _ : Unit => X).S) ∈ B.one.punct ↔ x ∈ B.punct := by rw [punct_pull]; rfl

theorem one_isSign {x : X.S} {ε : ℝ} : B.one.IsSign (⟨(), x⟩ : (NodedSurface.sigma fun _ : Unit => X).S) ε ↔ B.IsSign x ε := by
  have h1 := congrArg (fun A => (⟨(), x⟩ : (NodedSurface.sigma fun _ : Unit => X).S) ∈ A) (posAll_pull B (sigmaUnit X))
  have h2 := congrArg (fun A => (⟨(), x⟩ : (NodedSurface.sigma fun _ : Unit => X).S) ∈ A) (negAll_pull B (sigmaUnit X))
  exact or_congr (and_congr_left fun _ => iff_of_eq h1) (and_congr_left fun _ => iff_of_eq h2)

theorem one_isIface {x y : X.S} : B.one.IsIface (⟨(), x⟩ : (NodedSurface.sigma fun _ : Unit => X).S) ⟨(), y⟩ ↔ B.IsIface x y := isIface_pull _ _ _ _

theorem one_angle {x y : X.S} : B.one.angle (⟨(), x⟩ : (NodedSurface.sigma fun _ : Unit => X).S) ⟨(), y⟩ = B.angle x y := by
  ext v
  exact iff_of_eq (congrArg (· ∈ B.angle x y) (Prod.ext (congrArg (fun L : E2 →L[ℝ] E2 => L v.1) (sigmaUnit_D X ⟨(), x⟩)) (congrArg (fun L : E2 →L[ℝ] E2 => L v.2) (sigmaUnit_D X ⟨(), y⟩))))

end BuildingData

open BuildingData

namespace PubLim.Setup

variable {P : PubLim (Zn := fun n => NodedSurface.ofNodal (Z n)) B Bn} {𝒟 : SmallDiskStructure X} {F : Set X.S} {l : SphereScale} {𝒰 : Ultrafilter ℕ} (S : P.Setup J 𝒟 F l 𝒰) [T2Space Q] [CompactSpace Q]
  (hm : 2 ≤ m) (δ : WeightSequence J) (D : P.Deg 𝒟 F 𝒰) {A : ℝ} (hA : ∀ n, (NodedSurface.ofNodal (Z n)).surfaceIntegral (pullOm H.om (Bn n).u) ≤ A)
include S hm δ hA

/-! ## 3. The convergence of the maps -/

/-- **`u_n` comes close to the periodic orbit** near a puncture. -/
theorem u_punct {x : X.S} (hx : x ∈ B.punct) {R : orbits H} (hR : B.orbit x = some R) {γ : EmbeddedLoop E Q} (hγ : γ ∈ R.1.reps) {U : Set Q} (hU : IsOpen U) (hγU : range γ.1 ⊆ U) {t : ∀ n, (Z n).S} (ht : Near D.inp.degeneration t x)
    (hp : ∀ᶠ n in 𝒰, t n ∉ (Bn n).punct) : ∀ᶠ n in 𝒰, (Bn n).u (t n) ∈ U := by
  rcases (Deg.near_iff D).1 ht with ⟨hxn, q', hq', h1⟩ | ⟨hxn, h1⟩
  · -- a free puncture
    have hG : ((General.nodalPts X ∪ B.punct) \ {x}).Finite := (Set.Finite.union (NodedSurface.ofNodal X).finite_nodalPts S.pub.finite_punct).subset sdiff_subset
    obtain ⟨φ, hφ⟩ := (NodedSurface.ofNodal X).exists_isHolChart x
    obtain ⟨l₀, hl⟩ := exists_scl (X := X) hφ.1 hφ.2.1 (hG.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    let l' : SphereScale := ⟨max 2 l₀, le_max_left _ _⟩
    obtain ⟨h2, h3⟩ := hl l' (le_max_right _ _)
    have h4 := holChart_scl_chart (holChart_ofNodal hφ) l'
    have hx0 : scl l' φ x = 0 := (congrArg ((l'.1 : ℂ) * ·) hφ.2.1).trans (mul_zero _)
    have hxs : x ∈ (scl l' φ).source := by rw [scl_source]; exact hφ.1
    have hψ : (NodedSurface.ofNodal X).IsHolChart (scl l' φ) x := P1soHolChart.isHolChart ⟨h4.smooth, h4.smooth_symm, h4.holo⟩ hxs hx0
    have h5 : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 1 → (scl l' φ).symm z ∉ General.nodalPts X ∧ (scl l' φ).symm z ∉ B.punct := fun z hz0 hz => by
      have h6 : (scl l' φ).symm z ≠ x := fun h => norm_pos_iff.1 hz0 (by rw [← (scl l' φ).right_inv (h2 (mem_closedBall_zero_iff.2 (hz.trans (by norm_num)))), h, hx0])
      have h7 := h3 z (hz.trans (by norm_num))
      exact ⟨fun h => h7 ⟨Or.inl h, h6⟩, fun h => h7 ⟨Or.inr h, h6⟩⟩
    obtain ⟨κ, hκ, -, h6⟩ := S.exists_free_mem hm δ hx hψ h5 hR hγ hU hγU
    have h7 : Tendsto (fun n => scl l' φ (q' n)) 𝒰 (𝓝 0) := by
      have := ((scl l' φ).continuousAt hxs).tendsto.comp hq'
      rwa [hx0] at this
    filter_upwards [h1, h6, hp, hq'.eventually ((scl l' φ).open_source.mem_nhds hxs), h7.eventually (ball_mem_nhds _ hκ)] with n a1 a2 a3 a4 a5
    have hqx : q' n ≠ x := fun h => a3 (by
      rw [a1, h]
      rcases hx with (h' | ⟨y, h'⟩) | (h' | ⟨y, h'⟩)
      · exact Or.inl (Or.inl (by rw [(S.map n).pos_eq]; exact ⟨x, h', rfl⟩))
      · exact absurd (General.mem_nodalPts_of_mem_nodes h'.1).1 hxn
      · exact Or.inr (Or.inl (by rw [(S.map n).neg_eq]; exact ⟨x, h', rfl⟩))
      · exact absurd (General.mem_nodalPts_of_mem_nodes h'.1).2 hxn)
    have h8 := a2 (scl l' φ (q' n)) (norm_pos_iff.2 fun h => hqx (by rw [← (scl l' φ).left_inv a4, h, ← hx0, (scl l' φ).left_inv hxs])) (mem_ball_zero_iff.1 a5)
    exact Eq.subst (motive := fun p => (Bn n).u p ∈ U) ((congrArg (P.φ n) ((scl l' φ).left_inv a4)).trans a1.symm) h8
  · obtain ⟨κ, hκ, -, h2⟩ := S.exists_nbhd_mem hm δ (x := ⟨x, hxn⟩) hx hR hγ hU hγU
    filter_upwards [h2, h1 κ hκ, hp] with n a1 a2 a3 using a1 _ a2 a3

/-- **The convergence of the maps** in the sense of `GeometricLim`. -/
def geometricLim : GeometricLim (fun _ : Unit => D.inp.degeneration) B.one fun n => (Bn n).one where
  tr n _ := P.φ n
  free_disc _ x z hz := by
    rintro ⟨h1, h2⟩
    refine S.w.notMem x (𝒟.chart x z) (h2.trans (by norm_num)) ?_
    rw [SmallDiskStructure.pt, (𝒟.chart x).left_inv h1]; exact S.free_sub hz
  tr_inj n _ := (S.map n).injOn.mono fun z hz h => disjoint_left.1 S.pub.free_nodal hz h
  tr_nodal n _ z hz := (S.map n).image_notMem z fun h => disjoint_left.1 S.pub.free_nodal hz h
  tr_lim _ z hz := ⟨fun h => disjoint_left.1 S.pub.free_nodal hz h, fun _ => z, tendsto_const_nhds, Eventually.of_forall fun n => by rw [D.φ_eq]⟩
  neg_iff n _ y := by change y ∈ (Bn n).neg ↔ _; rw [(S.map n).neg_eq]; rfl
  mark_iff n _ y := by change y ∈ (Bn n).mark ↔ _; rw [(S.map n).mark_eq]; rfl
  pos_iff n _ y := by change y ∈ (Bn n).pos ↔ _; rw [(S.map n).pos_eq]; rfl
  g := P.g
  g_zero := P.g_zero
  g_succ := P.g_succ
  g_top := Eventually.of_forall S.top_eq
  s := P.s
  s_succ _ hj hg := S.s_succ hm δ D hA hj hg
  floor_near _ _ _ h := S.floor_near D h
  a_near _ _ _ hx h := S.a_near D (fun h' => hx (one_punct.2 h')) h
  u_near _ _ _ hx h := S.u_near D (fun h' => hx (one_punct.2 h')) h
  punct_near _ t x h ht := by
    have ht' : ∀ᶠ n in 𝒰, t n ∈ (Bn n).punct := ht.mono fun n hn => one_punct.1 hn
    have hx := S.mem_punct_of_near D h ht'
    refine ⟨one_punct.2 hx, fun ε hε => ?_, S.orbit_near hm δ D hA h ht'⟩
    obtain ⟨⟨ε', -, h1, h2⟩, -⟩ := S.punct_near D h ht'
    have h3 := one_isSign.1 hε
    have hd := (S.pub.isBuilding hm δ).disjoint_punct
    have : ε = ε' := by
      rcases h1 with ⟨a1, rfl⟩ | ⟨a1, rfl⟩ <;> rcases h3 with ⟨a2, rfl⟩ | ⟨a2, rfl⟩
      · rfl
      · exact absurd a2 (disjoint_left.1 hd a1)
      · exact absurd a1 (disjoint_left.1 hd a2)
      · rfl
    exact h2.mono fun n hn => one_isSign.2 (this ▸ hn)
  glue _ x hi hg := (S.glue hm δ D hA (one_isIface.1 hi) hg).mono fun n hn => hn.2
  u_punct _ x hx R hR γ hγ U hU hγU t ht hp := S.u_punct hm δ D hA (one_punct.1 hx) hR hγ hU hγU ht (hp.mono fun n hn h => hn (one_punct.2 h))

/-! ## 4. The angles -/

omit [T2Space Q] [CompactSpace Q] hm δ hA in
theorem areaMD_chart (x : General.nodalPts X) (v : E2) : X.areaMD (𝒟.chart x) x.1 v = (l.1 : ℂ) * (NodedSurface.ofNodal X).dφ (P.χ x.1) x.1 v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (P.χ x.1) x.1 ((NodedSurface.ofNodal X).dφ (P.χ x.1) x.1) := (P.hol x.1 x.2).hasMFDerivAt (P.hol x.1 x.2).1
  have h2 : HasFDerivAt (fun z : ℂ => (l.1 : ℂ) * z) ((ContinuousLinearMap.mul ℝ ℂ) l.1) (P.χ x.1 x.1) := ((ContinuousLinearMap.mul ℝ ℂ) l.1).hasFDerivAt
  have h3 := h2.hasMFDerivAt.comp x.1 h1
  have h4 : ⇑(𝒟.chart x) = (fun z : ℂ => (l.1 : ℂ) * z) ∘ P.χ x.1 := by rw [S.w.chart x]; rfl
  rw [NodalSurface.areaMD, h4]
  exact congrArg (fun L : E2 →L[ℝ] ℂ => L v) h3.mfderiv

/-- **The convergence of the angles** in the sense of `AngleLim`. -/
theorem angleLim : Nonempty (AngleLim (fun _ : Unit => D.inp.degeneration) B.one fun n => (Bn n).one) := by
  classical
  obtain ⟨N, Φ, hΦ⟩ := HasProperEmbedding.exists_emb (E := E) (Q := Q)
  choose rn h1 h2 h3 h4 using fun (x : General.nodalPts X) (hi : B.IsIface x.1 (partner x).1) => S.exists_dirs hm δ D hA hΦ hi
  let dir : General.nodalPts X → ℕ → ℂ := fun x => if hi : B.IsIface x.1 (partner x).1 then rn x hi else fun _ => 1
  have hdir : ∀ x (hi : B.IsIface x.1 (partner x).1), dir x = rn x hi := fun x hi => dif_pos hi
  refine ⟨{ dir := fun _ => dir, dir₀ := fun _ x => P.r x.1 (partner x).1, norm := fun _ x n => ?_, tendsto := fun _ x hx => ?_, c_eq := fun _ x hx => ?_, angle := fun _ x hx w => ?_, angle_n := fun _ x hx => ?_ }⟩
  · by_cases hi : B.IsIface x.1 (partner x).1
    · rw [hdir x hi]; exact h1 x hi n
    · simp only [dir, dif_neg hi, norm_one]
  · have hi : B.IsIface x.1 (partner x).1 := one_isIface.1 hx
    rw [hdir x hi]; exact h2 x hi
  · have hi : B.IsIface x.1 (partner x).1 := one_isIface.1 hx
    rw [hdir x hi]; exact h3 x hi
  · have hi : B.IsIface x.1 (partner x).1 := one_isIface.1 hx
    have e : w ∈ B.one.angle (inc (fun _ : Unit => X) () x.1) (inc (fun _ : Unit => X) () (partner x).1) ↔ w ∈ B.angle x.1 (partner x).1 := by rw [inc, inc, one_angle]
    rw [e, dProd, S.areaMD_chart, S.areaMD_chart]
    have h5 := P.angle x.1 (partner x).1 hi w.1 w.2
    have hl : (0 : ℝ) < l.1 := l.pos
    have hl' : (l.1 : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    refine h5.trans ⟨fun ⟨ρ, hρ, h6⟩ => ⟨l.1 * l.1 * ρ, by positivity, ?_⟩, fun ⟨ρ, hρ, h6⟩ => ⟨ρ / (l.1 * l.1), by positivity, ?_⟩⟩
    · push_cast; linear_combination ((l.1 : ℂ) * l.1) * h6
    · push_cast
      field_simp
      linear_combination h6
  · have hi : B.IsIface x.1 (partner x).1 := one_isIface.1 hx
    rw [hdir x hi]
    refine (h4 x hi).mono fun n hn hc w => ?_
    rw [inc, inc, one_angle]
    exact hn hc w.1 w.2

end PubLim.Setup

end SFT
