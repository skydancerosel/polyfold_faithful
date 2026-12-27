import SFT.Building.FamConvPoints
import SFT.Building.PiecesNearCore
import SFT.Building.FamConvOne

/-!
# The limit is holomorphic where the buildings are holomorphic

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 7, 8 and 12.1; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*,
Geom. Topol. 7 (2003), §5.

Let `q_i → B` in the coordinates of a family, and let `∂̄ q_i` vanish off the cores of the components which are not contained in `T`.  Then `B` is holomorphic on `T`: the maps converge in `C¹` at the points off the punctures and nodal
points, and the equation is closed.

* `AmbEq`: the equation of holomorphic strips in the ambient space of the target;
* **`FamConv.holAt_of_holOff`**: `B` is holomorphic at the points of `T` off the discs of the family;
* **`GluedHolOff.holCyl`**: the trivial cylinders of `B` are holomorphic, without a condition on the discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler SFT.Fredholm

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}

/-! ## 1. The equation in the ambient space -/

section Ambient

variable {Φ : Q → RN N}

/-- The tangent map of `Φ`, as a linear map `E → ℝᴺ` (`T_q Q = E`). -/
def tanE (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] (Φ : Q → RN N) (q : Q) : E →L[ℝ] RN N := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) Φ q

/-- **An extension of `J̃`** to `ℝ × ℝᴺ`, for a proper embedding `Φ` of `Q`. -/
structure JExt (J : H.CompatibleJ) (Φ : Q → RN N) where
  emb : IsProperEmbedding E Φ
  A : RN N → Tgt N →L[ℝ] Tgt N
  smooth_A : ContDiff ℝ ∞ A
  ext_A : ∀ (q : Q) (a : ℝ) (v : E), A (Φ q) (a, tanE E Φ q v) = ((J.Jtilde q (a, v)).1, tanE E Φ q (J.Jtilde q (a, v)).2)

theorem exists_jExt (J : H.CompatibleJ) (h : IsProperEmbedding E Φ) : Nonempty (JExt J Φ) := by
  obtain ⟨A, h1, h2, -⟩ := J.toCylJ.exists_extension h
  exact ⟨⟨h, A, h1, h2⟩⟩

/-- **The equation of holomorphic strips** `∂_s f + A(f) ∂_t f = 0` for maps `f : ℝ² → ℝ × ℝᴺ`, where `A` extends `J̃`. -/
def AmbEq (𝒜 : JExt J Φ) (f : ℝ × ℝ → Tgt N) (p : ℝ × ℝ) : Prop := fderiv ℝ f p (1, 0) + 𝒜.A (f p).2 (fderiv ℝ f p (0, 1)) = 0

theorem ambEq_iff (𝒜 : JExt J Φ) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} {p : ℝ × ℝ} (ha : DifferentiableAt ℝ a p) (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p) :
    AmbEq 𝒜 (fun q => (a q, Φ (u q))) p ↔ cylT E a u p (1, 0) + J.Jtilde (u p) (cylT E a u p (0, 1)) = 0 := by
  let τ : ℝ × E →L[ℝ] Tgt N := (ContinuousLinearMap.fst ℝ ℝ E).prod ((tanE E Φ (u p)).comp (ContinuousLinearMap.snd ℝ ℝ E))
  have hτ : Injective τ := fun v w h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show (v.1, tanE E Φ (u p) v.2) = (w.1, tanE E Φ (u p) w.2) from h)
    exact Prod.ext h1 (𝒜.emb.injective_mfderiv _ h2)
  have h1 : HasFDerivAt (fun q => Φ (u q)) ((tanE E Φ (u p)).comp (show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u p)) p :=
    (((𝒜.emb.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hu.hasMFDerivAt).hasFDerivAt
  have h2 : ∀ v, fderiv ℝ (fun q => ((a q, Φ (u q)) : Tgt N)) p v = τ (cylT E a u p v) := fun v => by
    rw [(ha.hasFDerivAt.prodMk h1).fderiv]; rfl
  have h3 : ∀ w : ℝ × E, 𝒜.A (Φ (u p)) (τ w) = τ (J.Jtilde (u p) w) := fun w => 𝒜.ext_A (u p) w.1 w.2
  unfold AmbEq
  rw [h2, h2]
  change τ _ + 𝒜.A (Φ (u p)) (τ _) = 0 ↔ _
  rw [h3, ← map_add]
  exact ⟨fun h => hτ (h.trans (map_zero τ).symm), fun h => by rw [h, map_zero]⟩

lemma AmbEq.congr {𝒜 : JExt J Φ} {f f' : ℝ × ℝ → Tgt N} {p : ℝ × ℝ} (h : AmbEq 𝒜 f p) (e : f' =ᶠ[𝓝 p] f) : AmbEq 𝒜 f' p := by
  unfold AmbEq
  rw [e.fderiv_eq, e.self_of_nhds]; exact h

lemma TgtHol.ambEq (𝒜 : JExt J Φ) {f : ℝ × ℝ → Tgt N} {p : ℝ × ℝ} (h : TgtHol J Φ f p) : AmbEq 𝒜 f p := by
  obtain ⟨a, u, h1, h2, h3, h4⟩ := h
  exact ((ambEq_iff 𝒜 (h2.differentiableAt (by simp)) (h3.mdifferentiableAt (by simp))).2 h4).congr h1

end Ambient

/-! ## 2. The limit -/

/-- Through every point goes a holomorphic strip whose derivative is onto. -/
theorem exists_strip (X : NodedSurface) (x : X.S) : ∃ (K : ℝ × ℝ → X.S) (p : ℝ × ℝ), K p = x ∧ HolStrip X.j K p ∧ ∀ v : E2, ∃ w : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) K p : ℝ × ℝ →L[ℝ] E2) w = v := by
  obtain ⟨φ, x', h1, h2, -, h3, h4⟩ := X.exists_shifted_chart x univ_mem
  have h5 : expPolar ((3 / 2 : ℝ), (0 : ℝ)) = φ x := by
    rw [h4, expPolar_eq_exp_lin]
    simp only [areaPLin_apply]
    push_cast
    congr 1; ring
  have h6 : expPolar ((3 / 2 : ℝ), (0 : ℝ)) ∈ φ.target := h5 ▸ φ.map_source h3
  have h7 : X.polar φ (3 / 2, 0) = x := (congrArg φ.symm h5).trans (φ.left_inv h3)
  refine ⟨X.polar φ, (3 / 2, 0), h7, holStrip_polar h1 h6, fun v => ?_⟩
  have h8 := h1.hasMFDerivAt_symm h3
  rw [← h5] at h8
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ) (3 / 2, 0) = (X.vec φ x).comp (expPolar ((3 / 2 : ℝ), (0 : ℝ)) • areaPLin) := (h8.comp _ (areaP_hasFDerivAt_expPolar _).hasMFDerivAt).mfderiv
  have h9 : expPolar ((3 / 2 : ℝ), (0 : ℝ)) ≠ 0 := by rw [expPolar_eq_exp_lin]; exact Complex.exp_ne_zero _
  set c : ℂ := (expPolar ((3 / 2 : ℝ), (0 : ℝ)))⁻¹ * X.dφ φ x v / (-2 * Real.pi) with hc
  have hpi : (-2 * Real.pi : ℂ) ≠ 0 := by
    have := Real.pi_ne_zero
    simp [this]
  refine ⟨(c.re, c.im), ?_⟩
  rw [key]
  change X.vec φ x (expPolar ((3 / 2 : ℝ), (0 : ℝ)) * areaPLin (c.re, c.im)) = v
  rw [areaPLin_apply, Complex.re_add_im, mul_div_cancel₀ _ hpi, mul_inv_cancel_left₀ h9, h1.vec_dφ h3]

/-- **From a strip to the surface**: if `(a, u)` satisfies the equation along a holomorphic strip through `x` whose derivative is onto, then it is holomorphic at `x`. -/
theorem hol_of_ambEq {X : NodedSurface} {Φ : Q → RN N} (𝒜 : JExt J Φ) {a : X.S → ℝ} {u : X.S → Q} {K : ℝ × ℝ → X.S} {p : ℝ × ℝ} (hK : HolStrip X.j K p) (hKs : ∀ v : E2, ∃ w : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) K p : ℝ × ℝ →L[ℝ] E2) w = v)
    (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a (K p)) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u (K p)) (d4 : AmbEq 𝒜 (fun q => (a (K q), Φ (u (K q)))) p) :
    ∀ v, X.tmap a u (K p) (X.j.J (K p) v) = J.Jtilde (u (K p)) (X.tmap a u (K p) v) := by
  have hKd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) K p := hK.1.mdifferentiableAt (by simp)
  have d5 := (ambEq_iff 𝒜 (a := fun q => a (K q)) (u := fun q => u (K q)) (ha.comp p hKd).differentiableAt (hu.comp p hKd)).1 d4
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => a (K q)) p = _ := mfderiv_comp p ha hKd
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun q => u (K q)) p = _ := mfderiv_comp p hu hKd
  let D : ℝ × ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) K p
  let τ : E2 →L[ℝ] ℝ × E := X.tmap a u (K p)
  have e : ∀ v : ℝ × ℝ, cylT E (fun q => a (K q)) (fun q => u (K q)) p v = τ (D v) := fun v => by
    unfold cylT
    rw [← mfderiv_eq_fderiv, h2, h3]; rfl
  rw [e, e] at d5
  have hj : D (0, 1) = X.j.J (K p) (D (1, 0)) := hK.2
  have hj2 : ∀ v, X.j.J (K p) (X.j.J (K p) v) = -v := fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (X.j.sq (K p))
  have hJ2 : ∀ v, J.Jtilde (u (K p)) (J.Jtilde (u (K p)) v) = -v := J.toCylJ.sq (u (K p))
  have g1 : τ (D (1, 0)) = -J.Jtilde (u (K p)) (τ (D (0, 1))) := eq_neg_of_add_eq_zero_left d5
  have g2 : τ (D (0, 1)) = J.Jtilde (u (K p)) (τ (D (1, 0))) := by rw [g1, map_neg, hJ2, neg_neg]
  have g3 : X.j.J (K p) (D (0, 1)) = -D (1, 0) := by rw [hj, hj2]
  intro v
  obtain ⟨w, rfl⟩ := hKs v
  change τ (X.j.J (K p) (D w)) = J.Jtilde (u (K p)) (τ (D w))
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hw]
  simp only [map_add, map_smul]
  rw [← hj, g3, map_neg, g2, hJ2, ← g2]

lemma ambEq_of_tendsto {Φ : Q → RN N} (𝒜 : JExt J Φ) {p : ℝ × ℝ} {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → ℝ × ℝ → Tgt N} {f₀ : ℝ × ℝ → Tgt N} (d1 : Tendsto (fun i => f i p) l (𝓝 (f₀ p)))
    (d2 : Tendsto (fun i => fderiv ℝ (f i) p) l (𝓝 (fderiv ℝ f₀ p))) (h : ∀ᶠ i in l, AmbEq 𝒜 (f i) p) : AmbEq 𝒜 f₀ p := by
  have a1 : Tendsto (fun i => 𝒜.A (f i p).2) l (𝓝 (𝒜.A (f₀ p).2)) := (𝒜.smooth_A.continuous.tendsto _).comp ((continuous_snd.tendsto _).comp d1)
  have a2 : ∀ v : ℝ × ℝ, Tendsto (fun i => fderiv ℝ (f i) p v) l (𝓝 (fderiv ℝ f₀ p v)) := fun v =>
    (isBoundedBilinearMap_apply.continuous.tendsto (fderiv ℝ f₀ p, v)).comp (d2.prodMk_nhds tendsto_const_nhds)
  have a3 := (a2 (1, 0)).add ((isBoundedBilinearMap_apply.continuous.tendsto (𝒜.A (f₀ p).2, fderiv ℝ f₀ p (0, 1))).comp (a1.prodMk_nhds (a2 (0, 1))))
  exact tendsto_nhds_unique (a3.congr' (h.mono fun i h => h)) tendsto_const_nhds

/-- **The equation is closed** under the convergence in the space of maps, at the points off the special points. -/
theorem ambEq_limit {X : NodedSurface} {Φ : Q → RN N} (𝒜 : JExt J Φ) (W : EndSystem X) (h3 : 2 ≤ 3) {K : ℝ × ℝ → X.S} {p : ℝ × ℝ} (hK : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ K p) (hp : K p ∉ W.pts) {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → (W.sp (Tgt N) 3 h3) 0} {u₀ : (W.sp (Tgt N) 3 h3) 0} (hu : Tendsto u l (𝓝 u₀)) (h : ∀ᶠ i in l, AmbEq 𝒜 (fun q => W.ev (Tgt N) h3 0 (K q) (u i)) p) :
    AmbEq 𝒜 (fun q => W.ev (Tgt N) h3 0 (K q) u₀) p := by
  obtain ⟨-, c1, c2⟩ := eventually_C1_local W (F := Tgt N) h3 hK hp u₀
  have hi : Tendsto (fun i => (u i, p)) l (𝓝 (u₀, p)) := hu.prodMk_nhds tendsto_const_nhds
  exact ambEq_of_tendsto 𝒜 (c1.tendsto.comp hi) (c2.tendsto.comp hi) h

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {v₀ : (ZSp δ hB N) 0} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ}

/-- **The limit of nearly holomorphic buildings is holomorphic on `T`**, at the points off the discs of the family. -/
theorem holAt_of_holOff [l.NeBot] (C : FamConv 𝓕 L β v₀ l αs) (𝒜 : JExt J L.emb) (hv : IsCenter 𝓕.𝔅 L v₀) {T : Set (NodedSurface.sigma Y).S} (hT : IsOpen T) {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀) (hol : C.HolOff T ℓ₀) (hs : C.StrFix T)
    {x : (NodedSurface.sigma Y).S} (hx : x ∈ T) (hd : ∀ z ∈ (endSystem δ hB).pts, x ∉ (𝓕.𝔅.chart z).symm '' closedBall 0 1) :
    ∀ v, (NodedSurface.sigma Y).tmap B.a B.u x ((NodedSurface.sigma Y).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma Y).tmap B.a B.u x v) := by
  let _ := hB.fintypeFree
  have hxp : x ∉ (endSystem δ hB).pts := fun h => hd x h (by
    have hc := 𝓕.𝔅.isHolChart ((mem_pts_iff hB).1 h)
    exact ⟨0, mem_closedBall_self zero_le_one, by rw [← hc.1.2.1]; exact (𝓕.𝔅.chart x).left_inv hc.1.1⟩)
  have hx1 : x ∉ B.punct := fun h => hxp ((mem_pts_iff hB).2 (.inl h))
  have hx2 : x ∉ (NodedSurface.sigma Y).nodalPts := fun h => hxp ((mem_pts_iff hB).2 (.inr h))
  have hxd : x ∉ deep 𝓕.𝔅 hB 2 := fun h => by
    obtain ⟨z, hz, h1⟩ := mem_iUnion₂.1 h
    refine hd z ((endSystem δ hB).finite_pts.mem_toFinset.1 hz) (image_mono (closedBall_subset_closedBall ?_) h1)
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  obtain ⟨K, p, hKp, hK, hKs⟩ := exists_strip (NodedSurface.sigma Y) x
  have hKc : ContinuousAt K p := hK.1.continuousAt
  have hnear : ∀ᶠ q in 𝓝 p, K q ∉ deep 𝓕.𝔅 hB 2 ∧ K q ∉ B.punct ∧ flo hB (K q) = flo hB x := by
    have h1 := hKc.eventually ((isClosed_deep (𝔅 := 𝓕.𝔅) (hB := hB) (by norm_num : (0 : ℝ) ≤ 2)).isOpen_compl.mem_nhds (hKp ▸ hxd))
    have h2 := hKc.eventually (hB.finite_punct.isClosed.isOpen_compl.mem_nhds (hKp ▸ hx1))
    have h3 := hKc.eventually (flo_near (hB := hB) (K p))
    filter_upwards [h1, h2, h3] with q a1 a2 a3 using ⟨a1, a2, a3.trans (by rw [hKp])⟩
  let F : ((endSystem δ hB).sp (Tgt N) 3 (by norm_num)) 0 → ℝ × ℝ → Tgt N := fun u q => (endSystem δ hB).ev (Tgt N) (by norm_num) 0 (K q) u
  -- the equation for the buildings
  have h1 : ∀ᶠ i in l, AmbEq 𝒜 (F (C.core i)) p := by
    filter_upwards [C.eventually_good hT hℓ hol hs, C.core_eq] with i G hc
    have h2 := G.strip x (κ := K) (p := p) hK (by
        rw [hKp]
        refine coreSet_subset_dom G.dom (T := ∅) (hB := hB) le_rfl (fun j hj => by linarith [G.len j hj]) ⟨notMem_empty _, fun z hz h => hd z hz (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)) h)⟩
        simp) (hKp ▸ hxp) (hKp ▸ fun h => h.1 hx)
      (fun j b r _ hr e => (hd (pairPt (j, b)) ((mem_pts_iff hB).2 (pairPt_mem _)) ⟨expPolar r, expPolar_mem_ball hr, (e.symm.trans hKp)⟩).elim) (.inl (hKp ▸ hx))
    refine (h2.ambEq 𝒜).congr ?_
    filter_upwards [hnear] with q hq
    exact (hc _ hq.1).trans (C.rdAt_eq i hq.2.2).symm
  have d3 : AmbEq 𝒜 (F C.core₀) p := ambEq_limit 𝒜 (endSystem δ hB) _ hK.1 (hKp ▸ hxp) C.core_lim h1
  have d4 : AmbEq 𝒜 (fun q => (B.a (K q), L.emb (B.u (K q)))) p := d3.congr (by
    filter_upwards [hnear] with q hq
    exact ((C.core₀_eq _ hq.1).trans (hv.1 _ hq.2.1)).symm)
  subst hKp
  exact hol_of_ambEq 𝒜 hK hKs ((hB.contMDiffAt_a le_rfl hx1 hx2).mdifferentiableAt one_ne_zero) ((hB.contMDiffAt_u le_rfl hx1 hx2).mdifferentiableAt one_ne_zero) d4

end FamConv

/-! ## 3. The trivial cylinders -/

section One

variable [CompactSpace Q]

/-- **A natural family with exactly one additional point on every trivial cylinder**, and discs in given neighbourhoods, which has data `FamTarget` for all loops, cut-off functions and centres. -/
theorem exists_one_target (hB : B.IsBuilding 3 (δ.δ 0).δ) {U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S} (hU : ∀ z, U z ∈ 𝓝 z) :
    ∃ (P' F' : Set (NodedSurface.sigma Y).S) (𝓕' : BuildingFamily B P' F') (ρ : ℝ), 𝓕'.IsNat ρ ∧ (OneOnCyl B P' ∧ P'.Finite ∧ Disjoint P' B.special ∧ ∀ c, HasStableComponents (Y c) (piecePts (B.special ∪ P') c)) ∧ (∀ z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕'.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      ∀ {N' : ℕ} (L' : BaseLoops B N') {β' : ℝ → ℝ} (hβ' : IsCutoff β') {v₀' : (ZSp δ hB N') 0} (_ : IsCenter 𝓕'.𝔅 L' v₀'), Nonempty (FamTarget 𝓕' L' hβ' v₀') := by
  obtain ⟨A, -, hA⟩ := exists_anchors hB
  obtain ⟨P', h1, -, h3, h4, h5⟩ := exists_oneOnCyl hB (F := ⋃ i, (A.Υ i : Set (NodedSurface.sigma Y).S)) (finite_iUnion fun i => (A.Υ i).finite_toSet)
  obtain ⟨𝓕', ρ, k1, k2, k3⟩ := exists_famTarget hB A hA P' (fun z hz => ⟨fun i hi => disjoint_left.1 h1 (Finset.mem_coe.2 hz) (.inr (mem_iUnion.2 ⟨i, hi⟩)), h5 z hz⟩) h3 hU
  exact ⟨P', _, 𝓕', ρ, k1, ⟨h4, P'.finite_toSet, h1.mono_right subset_union_left, h3⟩, k2, fun L' β' hβ' v₀' hc => k3 L' hβ' hc⟩

/-- **The trivial cylinders of the limit are holomorphic**: let `q_i` be glued with parameters `p_i → 0` of a family of `B`, with `∂̄ q_i = 0` off the cores of the components which are not trivial cylinders; then `B` is holomorphic on its
trivial cylinders. -/
theorem holCyl_of_gluedHolOff [HasProperEmbedding E Q] {𝓕 : BuildingFamily B P₀ F₀} {L : BaseLoops B N} {β : ℝ → ℝ} (hβ : IsCutoff β) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) {ι : Type*} {l : Filter ι} [l.NeBot]
    {αs : ι → Building H 3 (δ.δ 0).δ} {ℓ₀ : ℝ} (hℓ : 0 ≤ ℓ₀) {p : ι → (𝓕.PSp N hB) 0} (hp : Tendsto p l (𝓝 (𝓕.pZero N hB v₀))) (h : ∀ᶠ i in l, GluedHolOff 𝓕 L β (cylSet B) ℓ₀ (p i) (αs i)) : HolCyl B J := by
  intro x hx hx1 hx2
  obtain ⟨P', F', 𝓕', ρ, k1, ⟨k2, -⟩, k3, k4⟩ := exists_one_target (hB := hB) (U := fun z => {y | z ≠ x → y ≠ x}) fun z => by
    by_cases hz : z = x
    · simp [hz]
    · filter_upwards [isOpen_ne.mem_nhds hz] with y hy _ using hy
  obtain ⟨v₀', hc⟩ := exists_center 𝓕'.𝔅 L hB
  obtain ⟨𝔗⟩ := k4 L hβ hc
  obtain ⟨C, ℓ₁, h1, h2⟩ := FamConv.change_holOff hβ h₀ 𝔗 (Building.Iso.refl _) hℓ hp h
  obtain ⟨𝒜⟩ := exists_jExt J (IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion : IsProperEmbedding E L.emb)
  refine C.holAt_of_holOff 𝒜 hc isOpen_cylSet h1 h2 (k1.strFix k2 C) hx fun z hz hxz => ?_
  have hz' := (mem_pts_iff hB).1 hz
  exact k3 z hz' hxz (fun e => (e ▸ hz').elim hx1 hx2) rfl

end One

end SFT
