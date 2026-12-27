import SFT.Building.ConvergesFields
import SFT.Building.ConvergesHolomorphic
import SFT.Building.PiecesNearWalkCurve

/-!
# The discs at the special points in convergent buildings

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3 and 10.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Lecture 10 and Theorem 11.3.

Let the buildings `B_n` converge to `B`, and let their domains be the surfaces `S_{c_n}` glued from the domain `S` of `B` (`DomRep`).

* `exists_eventually_of_section`: a statement on `n` and `k` holds for one `k` and almost all `n`, if it holds along all sequences `k_n → ∞`.
* **`DomRep.eventually_notMem_punct`**: the points of `S°` which are neither nodal points nor punctures give no punctures of `B_n`.
* **`DomRep.eventually_cylHol_dom`**: the maps of the `B_n`, read on `S°`, are `J̃`-holomorphic at all these points.
* **`DomRep.exists_depth`**: near a puncture `x` of `B`, on the disc `{s ≥ S}` of `x` and up to the depth `S` of the disc at the other side if the neck is glued, the maps `u_n` have values in a given neighbourhood of the periodic orbit.
* **`DomRep.exists_depth_node`**: the corresponding statement at the nodal points inside the floors.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

/-! ## 1. A diagonal argument -/

/-- **A diagonal argument.** If `P n (k_n)` holds for almost all `n`, for every sequence `k_n → ∞`, then for some `k` the statement `P n k` holds for almost all `n`. -/
theorem exists_eventually_of_section {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {P : ℕ → ℕ → Prop} (h : ∀ K : ℕ → ℕ, Tendsto K 𝒰 atTop → ∀ᶠ n in 𝒰, P n (K n)) : ∃ k, ∀ᶠ n in 𝒰, P n k := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k, ∀ᶠ n in 𝒰, ¬P n k := hcon
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => ¬P n k) n
  have h2 : ∀ k, ∀ᶠ n in 𝒰, k ≤ K n ∧ ¬P n (K n) := fun k => by
    filter_upwards [h1 k, h𝒰 (eventually_ge_atTop k)] with n a b
    exact ⟨Nat.le_findGreatest b a, Nat.findGreatest_spec (P := fun k => ¬P n k) b a⟩
  obtain ⟨n, a, b⟩ := ((h2 0).and (h K (tendsto_atTop.2 fun k => (h2 k).mono fun n a => a.1))).exists
  exact a.2 b

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}

/-- A sequence which converges in a disjoint union lies in one piece. -/
theorem exists_piece_seq {ι : Type} {l : Filter ι} {p : ι → (NodedSurface.sigma X).S} {z : (NodedSurface.sigma X).S} (h : Tendsto p l (𝓝 z)) :
    ∃ q : ι → (X z.1).S, Tendsto q l (𝓝 z.2) ∧ ∀ᶠ i in l, p i = inc X z.1 (q i) := by
  classical
  have ho : IsOpenEmbedding (inc X z.1) := IsOpenEmbedding.sigmaMk (σ := fun c => (X c).S) (i := z.1)
  have h1 : ∀ᶠ i in l, p i ∈ range (inc X z.1) := h (ho.isOpen_range.mem_nhds ⟨z.2, rfl⟩)
  let q : ι → (X z.1).S := fun i => if h : p i ∈ range (inc X z.1) then h.choose else z.2
  have h2 : ∀ᶠ i in l, p i = inc X z.1 (q i) := by
    filter_upwards [h1] with i hi
    have e : q i = hi.choose := dif_pos hi
    rw [e]; exact hi.choose_spec.symm
  refine ⟨q, ho.isInducing.tendsto_nhds_iff.2 (h.congr' (h2.mono fun i a => a)), h2⟩

/-! ## 2. The points of the glued surfaces -/

variable {𝒟 : ∀ c, SmallDiskStructure (X c)} {δ₀ : OrbitsStar H → ℝ} {B : BuildingData H (NodedSurface.sigma X)} {P F₀ : Set (NodedSurface.sigma X).S}

namespace DomRep

section Gen

variable {ι : Type} {𝒰 : Ultrafilter ι} {Z : ι → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕)

/-- The point of the domain of `B_n` which belongs to the point `y` of `S`. -/
def pnt (i : ι) (y : (NodedSurface.sigma X).S) : (NodedSurface.sigma (Z i)).S := inc (Z i) y.1 (R.pt i y.1 y.2)

/-- Points which are not nodal give points which are not nodal. -/
theorem eventually_notMem_nodal : ∀ᶠ i in 𝒰, ∀ c, ∀ y ∈ (𝓕.𝔅.𝒟 c).dom (R.cc i c), y ∉ General.nodalPts (X c) → R.pt i c y ∉ General.nodalPts (Z i c) := by
  refine eventually_all.2 fun c => ?_
  filter_upwards [(R.rep c).iso] with i ⟨hk, e, he⟩ y hy hy' h
  have h3 : e.φ ((𝓕.𝔅.𝒟 c).proj (R.cc i c) y) ∈ General.nodalPts (Z i c) := by rw [he]; exact h
  have h4 := (nodalMap e.symm ⟨_, h3⟩).2
  rw [nodalMap_coe] at h4
  exact proj_notMem_nodalPts hk hy hy' ((congrArg (· ∈ General.nodalPts _) (e.φ.symm_apply_apply ((𝓕.𝔅.𝒟 c).proj (R.cc i c) y))).mp h4)

/-- **The punctures of the `B_n`** come from nodal points and punctures of `B`. -/
theorem eventually_notMem_punct (hB : B.IsShape) : ∀ᶠ i in 𝒰, ∀ y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i), y ∉ (NodedSurface.sigma X).nodalPts → y ∉ B.punct → R.pnt i y ∉ (Bn i).punct := by
  have hfr : B.free.Finite := (hB.finite_neg.union hB.finite_mark).union hB.finite_pos
  have F3 : ∀ᶠ i in 𝒰, ∀ z ∈ B.free, R.pt i z.1 z.2 = Λ.tr i z.1 z.2 := (eventually_all_finite hfr).2 fun z hz => R.free z.1 z.2 hz
  filter_upwards [R.eventually_notMem_nodal, F3, eventually_all.2 fun c => (R.rep c).iso] with i h1 h2 h3 ⟨c, y⟩ hy hy' hyp h
  obtain ⟨hk, e, he⟩ := h3 c
  have hn := h1 c y hy fun h => hy' (mem_nodalPts_sigma.2 h)
  -- the free punctures
  have key : ∀ z, inc X c z ∈ B.free → Λ.tr i c z = R.pt i c y → z = y := fun z hz h4 => by
    have h5 : R.pt i c z = R.pt i c y := (h2 _ hz).trans h4
    have h6 : (𝓕.𝔅.𝒟 c).proj (R.cc i c) z = (𝓕.𝔅.𝒟 c).proj (R.cc i c) y := e.φ.injective ((he _).trans (h5.trans (he _).symm))
    have hc : inc X c z ∈ MultiDisks.core 𝓕.𝔅.𝒟 (R.cc i) := 𝓕.𝔅.free_subset_core _ hz
    exact ((SmallDiskStructure.proj_eq_iff (MultiDisks.core_subset_dom hc) hy).1 h6).resolve_right fun ⟨w, hr⟩ =>
      MultiDisks.Rel.not_mem_core (𝒟 := 𝓕.𝔅.𝒟) (q := ⟨c, y⟩) ⟨c, w, z, y, rfl, rfl, hr⟩ hc
  have hif : ∀ z z', (Bn i).IsIface z z' → z ∈ (NodedSurface.sigma (Z i)).nodalPts ∧ z' ∈ (NodedSurface.sigma (Z i)).nodalPts := fun z z' h => h.mem_nodalPts
  rcases h with (h | ⟨z', h⟩) | (h | ⟨z', h⟩)
  · obtain ⟨z, hz, h4⟩ := (Λ.pos_iff i c _).1 h
    exact hyp (key z (Or.inr hz) h4 ▸ Or.inl (Or.inl hz))
  · exact hn (mem_nodalPts_sigma.1 (hif _ _ h).1)
  · obtain ⟨z, hz, h4⟩ := (Λ.neg_iff i c _).1 h
    exact hyp (key z (Or.inl (Or.inl hz)) h4 ▸ Or.inr (Or.inl hz))
  · exact hn (mem_nodalPts_sigma.1 (hif _ _ h).2)

/-- **The maps of the `B_n` on `S°` are holomorphic** at all points which are neither nodal points nor punctures. -/
theorem eventually_cylHol_dom {J : H.CompatibleJ} (hB : B.IsShape) (hBn : ∀ n, (Bn n).IsBuilding 3 δ₀)
    (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v)) :
    ∀ᶠ i in 𝒰, ∀ c, ∀ y ∈ (𝓕.𝔅.𝒟 c).dom (R.cc i c), y ∉ General.nodalPts (X c) → inc X c y ∉ B.punct →
      CylHol J.Jtilde ((𝓕.S.G c).𝔡.j (R.v i c)) (fun y => (Bn i).a (inc (Z i) c (R.pt i c y))) (fun y => (Bn i).u (inc (Z i) c (R.pt i c y))) y := by
  filter_upwards [R.eventually_notMem_nodal, R.eventually_notMem_punct hB, eventually_all.2 fun c => (R.rep c).iso] with i h1 h2 h3 c y a2 a3 a5
  obtain ⟨hk, e, he⟩ := h3 c
  have a4 := h1 c y a2 a3
  have a1 : inc (Z i) c (R.pt i c y) ∉ (Bn i).punct := h2 ⟨c, y⟩ a2 (fun h => a3 (mem_nodalPts_sigma.1 h)) a5
  have hψ : R.ψ i c = e.φ := funext fun p => (he p).symm
  have h3 := ((hBn i).cylHol J (hh i) a1 fun h => a4 (mem_nodalPts_sigma.1 h)).piece
  have k1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ((𝓕.𝔅.𝒟 c).proj (R.cc i c)) y := GluingRel.contMDiffAt_proj (G := (𝓕.𝔅.𝒟 c).plumb (R.cc i c)) a2
  have k2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (R.ψ i c) ((𝓕.𝔅.𝒟 c).proj (R.cc i c) y) := by rw [hψ]; exact e.φ.contMDiff _
  refine CylHol.comp (f := R.pt i c) h3 (k2.comp y k1) fun v => ?_
  have k3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.pt i c) y = _ := mfderiv_comp y (k2.mdifferentiableAt (by simp)) (k1.mdifferentiableAt (by simp))
  have k4 : ∀ w : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (R.pt i c) y : E2 →L[ℝ] E2) w =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) e.φ ((𝓕.𝔅.𝒟 c).proj (R.cc i c) y) : E2 →L[ℝ] E2) (((𝓕.𝔅.𝒟 c).plumb (R.cc i c)).dproj y w) := fun w => by
    rw [k3, ← hψ]; rfl
  rw [k4, k4, proj_holo hk a2]
  have k5 := congrArg (fun T : E2 →L[ℝ] E2 => T (((𝓕.𝔅.𝒟 c).plumb (R.cc i c)).dproj y v)) (e.holo ((𝓕.𝔅.𝒟 c).proj (R.cc i c) y))
  refine k5.trans ?_
  have k6 : e.φ ((𝓕.𝔅.𝒟 c).proj (R.cc i c) y) = R.pt i c y := he _
  rw [← k6]; rfl

end Gen

end DomRep

/-! ## 3. The discs -/

omit [T2Space Q] in
/-- The points of the disc of `z` other than `z` are neither nodal points nor punctures. -/
theorem polar_notMem_special (𝔅 : BuildingDisks B) {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    (NodedSurface.sigma X).polar (𝔅.chart z) p ∉ B.punct ∪ (NodedSurface.sigma X).nodalPts := fun h => by
  have hw : expPolar p ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  obtain ⟨h1, h2⟩ := 𝔅.isHolChart hz
  have h3 : (NodedSurface.sigma X).polar (𝔅.chart z) p ∈ (𝔅.chart z).symm '' closedBall 0 1 := ⟨_, hw, rfl⟩
  have h4 : z = (NodedSurface.sigma X).polar (𝔅.chart z) p := by_contra fun hne => Set.disjoint_left.1 (𝔅.disjoint_disc hz h hne) h3 (𝔅.mem_disc h)
  have h5 : 𝔅.chart z ((NodedSurface.sigma X).polar (𝔅.chart z) p) = expPolar p := (𝔅.chart z).right_inv (h2 hw)
  rw [← h4, h1.2.1] at h5
  exact expPolar_ne_zero p h5.symm

/-- **The points of the discs in the glued surfaces.** -/
theorem polar_mem_dom_of (𝔅 : BuildingDisks B) (hB : B.IsShape) {m : MultiPar X} (hm : ∀ c x, ‖(m c).at' x‖ ≤ 1) {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts) {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (h : m.at' z ≠ 0 → ‖m.at' z‖ < ‖expPolar p‖) : (NodedSurface.sigma X).polar (𝔅.chart z) p ∈ MultiDisks.dom 𝔅.𝒟 m := by
  have hw : expPolar p ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have h2 := (𝔅.isHolChart hz).2
  set y := (NodedSurface.sigma X).polar (𝔅.chart z) p with hy
  have h3 : y ∈ (𝔅.chart z).symm '' closedBall 0 1 := ⟨_, hw, rfl⟩
  intro x hx hq
  set z' : (NodedSurface.sigma X).S := ⟨y.1, x.1⟩ with hz'
  have hz1 : z' ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts := Or.inr (mem_nodalPts_sigma.2 x.2)
  have hc : 𝔅.chart z' = sigmaChart y.1 ((𝔅.𝒟 y.1).chart x) := chart_iface hB 𝔅 x
  have h4 : y ∈ (𝔅.chart z').symm '' closedBall 0 1 := by
    rw [hc, image_nodal]
    exact ⟨y.2, ⟨hq.1, hq.2.trans (hm _ _)⟩, rfl⟩
  have h5 : z = z' := by_contra fun hne => Set.disjoint_left.1 (𝔅.disjoint_disc hz hz1 hne) h3 h4
  have h6 : m.at' z = (m y.1).at' x := by rw [h5]; exact m.at_mk x
  have h7 : 𝔅.chart z y = expPolar p := (𝔅.chart z).right_inv (h2 hw)
  rw [h5, hc] at h7
  have h8 : (𝔅.𝒟 y.1).chart x y.2 = expPolar p := (sigmaChart_apply y.1 _ y.2).symm.trans h7
  have h9 := h (by rwa [h6])
  rw [h6, ← h8] at h9
  exact absurd hq.2 (not_le.2 h9)

namespace DomRep

variable {𝒰 : Ultrafilter ℕ} {Z : ℕ → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} (R : DomRep Λ 𝓕)

include R in
theorem eventually_le_one : ∀ᶠ i in 𝒰, ∀ c x, ‖(R.cc i c).at' x‖ ≤ 1 := eventually_all.2 fun c => eventually_all.2 fun x =>
  ((R.at_lim c x).norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact one_pos))).mono fun i h => h.le

/-- **Uniform statements deep in the discs.** Let `z` be a nodal point or a puncture. If `T_n(t_n)` holds for almost all `n` along all sequences of points of the `B_n` which are not punctures and which come near `z`, then there is a depth `S` such that `T_n`
holds for almost all `n` at all points of the disc of `z` with `s ≥ S`, up to `s ≤ R_n - S` if the neck of length `R_n` at `z` is glued. -/
theorem exists_depth_of_near (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsShape) {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts) {T : ∀ i, (NodedSurface.sigma (Z i)).S → Prop}
    (h : ∀ t : ∀ i, (Z i z.1).S, Near (Φ z.1) t z.2 → (∀ᶠ i in 𝒰, inc (Z i) z.1 (t i) ∉ (Bn i).punct) → ∀ᶠ i in 𝒰, T i (inc (Z i) z.1 (t i))) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ i in 𝒰, ∀ p : ℝ × ℝ, S ≤ p.1 → ((R.cc i).at' z ≠ 0 → ‖(R.cc i).at' z‖ ≤ Real.exp (-2 * Real.pi * S) * ‖expPolar p‖) → T i (R.pnt i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)) := by
  suffices key : ∀ K : ℕ → ℕ, Tendsto K 𝒰 atTop → ∀ᶠ i in 𝒰, ∀ p : ℝ × ℝ, ((K i + 1 : ℕ) : ℝ) ≤ p.1 → ((R.cc i).at' z ≠ 0 → ‖(R.cc i).at' z‖ ≤ Real.exp (-2 * Real.pi * ((K i + 1 : ℕ) : ℝ)) * ‖expPolar p‖) →
      T i (R.pnt i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)) by
    obtain ⟨k, hk⟩ := exists_eventually_of_section h𝒰 (P := fun i k => ∀ p : ℝ × ℝ, ((k + 1 : ℕ) : ℝ) ≤ p.1 → ((R.cc i).at' z ≠ 0 → ‖(R.cc i).at' z‖ ≤ Real.exp (-2 * Real.pi * ((k + 1 : ℕ) : ℝ)) * ‖expPolar p‖) →
      T i (R.pnt i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p))) key
    exact ⟨((k + 1 : ℕ) : ℝ), Nat.cast_nonneg _, hk⟩
  classical
  intro K hK
  by_contra hcon
  have h1 := Ultrafilter.eventually_not.2 hcon
  push Not at h1
  let p : ℕ → ℝ × ℝ := fun i => if h : ∃ p : ℝ × ℝ, ((K i + 1 : ℕ) : ℝ) ≤ p.1 ∧ ((R.cc i).at' z ≠ 0 → ‖(R.cc i).at' z‖ ≤ Real.exp (-2 * Real.pi * ((K i + 1 : ℕ) : ℝ)) * ‖expPolar p‖) ∧
    ¬T i (R.pnt i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)) then h.choose else 0
  have hp : ∀ᶠ i in 𝒰, ((K i + 1 : ℕ) : ℝ) ≤ (p i).1 ∧ ((R.cc i).at' z ≠ 0 → ‖(R.cc i).at' z‖ ≤ Real.exp (-2 * Real.pi * ((K i + 1 : ℕ) : ℝ)) * ‖expPolar (p i)‖) ∧
      ¬T i (R.pnt i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) (p i))) := by
    filter_upwards [h1] with i hi
    have e : p i = hi.choose := dif_pos hi
    rw [e]; exact hi.choose_spec
  have hK' : Tendsto (fun i => ((K i + 1 : ℕ) : ℝ)) 𝒰 atTop := tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun i => Nat.le_succ (K i)) hK)
  have hexp : Tendsto (fun i => Real.exp (-2 * Real.pi * ((K i + 1 : ℕ) : ℝ))) 𝒰 (𝓝 0) := Real.tendsto_exp_atBot.comp (hK'.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
  have hw : Tendsto (fun i => expPolar (p i)) 𝒰 (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [hp] with i hi
    rw [GWMemoir.norm_expPolar]
    exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, hi.1])
  obtain ⟨hc, ht⟩ := 𝓕.𝔅.isHolChart hz
  set y : ℕ → (NodedSurface.sigma X).S := fun i => (NodedSurface.sigma X).polar (𝓕.𝔅.chart z) (p i) with hy
  have hsz : (𝓕.𝔅.chart z).symm 0 = z := by rw [← hc.2.1]; exact (𝓕.𝔅.chart z).left_inv hc.1
  have hyz : Tendsto y 𝒰 (𝓝 z) := by
    have h2 := ((𝓕.𝔅.chart z).continuousAt_symm (ht (mem_closedBall_self zero_le_one))).tendsto.comp hw
    rwa [hsz] at h2
  obtain ⟨q, hq, hyq⟩ := exists_piece_seq hyz
  have hp0 : ∀ᶠ i in 𝒰, 0 ≤ (p i).1 := hp.mono fun i hi => (Nat.cast_nonneg _).trans hi.1
  have hd : ∀ᶠ i in 𝒰, y i ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (R.cc i) := by
    filter_upwards [hp, hp0, R.eventually_le_one] with i h2 h3 h4
    refine polar_mem_dom_of 𝓕.𝔅 hB h4 hz h3 fun h5 => (h2.2.1 h5).trans_lt ?_
    have h6 : 0 < ‖expPolar (p i)‖ := norm_pos_iff.2 (expPolar_ne_zero _)
    refine mul_lt_of_lt_one_left h6 ?_
    rw [← Real.exp_zero, Real.exp_lt_exp]
    have h7 : (0 : ℝ) < ((K i + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
    nlinarith [Real.pi_pos]
  have hd' : ∀ᶠ i in 𝒰, q i ∈ (𝓕.𝔅.𝒟 z.1).dom (R.cc i z.1) := by
    filter_upwards [hd, hyq] with i h2 h3
    rw [h3] at h2; exact h2
  have hnear : Near (Φ z.1) (fun i => R.pt i z.1 (q i)) z.2 := R.near hq hd' fun x hx => by
    have hzx : z = inc X z.1 x.1 := Sigma.ext rfl (heq_of_eq hx)
    have hch : 𝓕.𝔅.chart z = sigmaChart z.1 ((𝓕.𝔅.𝒟 z.1).chart x) := (congrArg 𝓕.𝔅.chart hzx).trans (chart_iface hB 𝓕.𝔅 x)
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards [hp, hp0, hyq] with i h2 h3 h4
    have hw1 : expPolar (p i) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    have h5 : 𝓕.𝔅.chart z (y i) = expPolar (p i) := (𝓕.𝔅.chart z).right_inv (ht hw1)
    rw [h4, hch] at h5
    have h6 : (𝓕.𝔅.𝒟 z.1).chart x (q i) = expPolar (p i) := (sigmaChart_apply z.1 _ (q i)).symm.trans h5
    have h7 : (R.cc i).at' z = (R.cc i z.1).at' x := (congrArg (R.cc i).at' hzx).trans ((R.cc i).at_mk x)
    have h8 : 0 < ‖expPolar (p i)‖ := norm_pos_iff.2 (expPolar_ne_zero _)
    rw [h6, norm_div, div_le_iff₀ h8, ← h7]
    by_cases h9 : (R.cc i).at' z = 0
    · rw [h9, norm_zero]; positivity
    · exact h2.2.1 h9
  have hnp : ∀ᶠ i in 𝒰, inc (Z i) z.1 (R.pt i z.1 (q i)) ∉ (Bn i).punct := by
    filter_upwards [hd, hyq, hp0, R.eventually_notMem_punct hB] with i h2 h3 h4 h5
    have h6 := polar_notMem_special 𝓕.𝔅 hz h4
    have h7 := h5 _ h2 (fun h => h6 (Or.inr h)) fun h => h6 (Or.inl h)
    rw [h3] at h7; exact h7
  obtain ⟨i, h2, h3, h4⟩ := ((h _ hnear hnp).and (hp.and hyq)).exists
  refine h3.2.2 ?_
  change T i (R.pnt i (y i))
  rw [h4]; exact h2

/-- **Near a puncture `z` of `B`**, on the glued necks and on the half-cylinders which are not glued, the maps `u_n` have values in a given neighbourhood of the periodic orbit, from a depth `S` on. -/
theorem exists_depth (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsShape) {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct) {P : orbits H} (hP : B.orbit z = some P) {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.1.reps) {U : Set Q} (hU : IsOpen U)
    (hγU : range γ.1 ⊆ U) : ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ i in 𝒰, ∀ p : ℝ × ℝ, S ≤ p.1 → ((R.cc i).at' z ≠ 0 → ‖(R.cc i).at' z‖ ≤ Real.exp (-2 * Real.pi * S) * ‖expPolar p‖) →
      (Bn i).u (R.pnt i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)) ∈ U :=
  R.exists_depth_of_near h𝒰 hB (Or.inl hz) (T := fun i x => (Bn i).u x ∈ U) fun t ht ht' => Λ.u_punct z.1 z.2 hz P hP γ hγ U hU hγU t ht ht'

/-- **Near a nodal point `z` inside a floor** the maps are near the value of `B` at `z`, from a depth `S` on. -/
theorem exists_depth_node (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsShape) {z : (NodedSurface.sigma X).S} (hz : z ∈ (NodedSurface.sigma X).nodalPts) (hz' : z ∉ B.punct) {V : Set (ℝ × Q)} (hV : V ∈ 𝓝 (B.a z, B.u z)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ i in 𝒰, ∀ p : ℝ × ℝ, S ≤ p.1 → ((R.cc i).at' z ≠ 0 → ‖(R.cc i).at' z‖ ≤ Real.exp (-2 * Real.pi * S) * ‖expPolar p‖) →
      ((Bn i).a (R.pnt i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)) - Λ.s (B.floor z) i, (Bn i).u (R.pnt i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p))) ∈ V :=
  R.exists_depth_of_near h𝒰 hB (Or.inr hz) (T := fun i x => ((Bn i).a x - Λ.s (B.floor z) i, (Bn i).u x) ∈ V) fun t ht _ =>
    ((Λ.a_near z.1 t z.2 hz' ht).prodMk_nhds (Λ.u_near z.1 t z.2 hz' ht)).eventually hV

end DomRep

end SFT
