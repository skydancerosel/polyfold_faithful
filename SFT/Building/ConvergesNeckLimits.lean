import SFT.Building.ConvergesNeckRead

/-!
# Convergence of the maps on bounded parts of the cylinders

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.3 and 10.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*
(arXiv 1808.07147), Lecture 10 and Theorem 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.2.

* `eventually_uniform`: convergence with all derivatives at the points of `S × ℝ`, `S` compact, of maps of period `1` in `t` is uniform.
* `DomRep.smoothConvAt_readS`: the maps of the `B_n`, read on `S`, converge with all derivatives at all points which are neither punctures nor nodal points.
* `DomRep.exists_strip_conv`: the same in the polar coordinates of a disc, also for `s > -η`.
* **`DomRep.locTendsto_strip`**: if the map of `B` along the half-cylinder at `z` is `S(s, t) + h₀(s, t)` with a smooth map `S`, then the differences of the maps of the `B_n` and `S` converge to `h₀` in `H³` on every bounded part
  of the half-cylinder, in the sense in which this is used for the charts (`LocTendsto`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory
open SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem BuildingData

/-! ## 1. Uniform convergence -/

/-- **Uniform convergence on `S × ℝ`** for maps of period `1` in the second variable. -/
theorem eventually_uniform {ι : Type*} {l : Filter ι} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ι → ℝ × ℝ → V} {f₀ : ℝ × ℝ → V} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ p : ℝ × ℝ, p.1 ∈ S → PointJetConv ⊤ l f f₀ p) (hf : ∀ i s t, f i (s, t + 1) = f i (s, t)) (hf₀ : ∀ s t, f₀ (s, t + 1) = f₀ (s, t)) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p : ℝ × ℝ, p.1 ∈ S → ContDiffAt ℝ ∞ (f i) p ∧ ∀ j ≤ N, ‖iteratedFDeriv ℝ j (fun x => f i x - f₀ x) p‖ ≤ ε := by
  have h1 : ∀ p ∈ S ×ˢ Icc (0 : ℝ) 1, {q : ι × (ℝ × ℝ) | ContDiffAt ℝ ∞ (f q.1) q.2 ∧ ∀ j ≤ N, ‖iteratedFDeriv ℝ j (fun x => f q.1 x - f₀ x) q.2‖ ≤ ε} ∈ l ×ˢ 𝓝 p := fun p hp => by
    have h2 := h p hp.1
    have h3 : ∀ᶠ q in l ×ˢ 𝓝 p, ∀ j ∈ Finset.range (N + 1), ‖iteratedFDeriv ℝ j (fun x => f q.1 x - f₀ x) q.2‖ ≤ ε := (Finset.eventually_all _).2 fun j _ => by
      have h3 : PointJetConv ⊤ l (fun i x => f i x - f₀ x) (fun x => f₀ x - f₀ x) p :=
        (h2.prodMk (PointJetConv.const (l := l) (N := ⊤) h2.smooth_lim)).smooth_comp (g₂ := fun x : V × V => x.1 - x.2) (Eventually.of_forall fun _ => (contDiff_fst.sub contDiff_snd).contDiffAt)
      have h4 := (h3.tendsto j (by simp)).norm
      have e : iteratedFDeriv ℝ j (fun x : ℝ × ℝ => f₀ x - f₀ x) p = 0 := by
        rw [show (fun x : ℝ × ℝ => f₀ x - f₀ x) = fun _ => 0 from funext fun x => sub_self _, iteratedFDeriv_fun_zero]; rfl
      rw [e, norm_zero] at h4
      exact (h4.eventually (gt_mem_nhds hε)).mono fun q hq => hq.le
    filter_upwards [h2.smooth, h3] with q a b using ⟨a, fun j hj => b j (Finset.mem_range.2 (by omega))⟩
  have h2 := (hS.prod isCompact_Icc).mem_prod_nhdsSet_of_forall h1
  obtain ⟨A, hA, W, hW, hAW⟩ := mem_prod_iff.1 h2
  filter_upwards [hA] with i hi p hp
  set k : ℤ := ⌊p.2⌋ with hk
  have hq : (p.1, p.2 - k) ∈ S ×ˢ Icc (0 : ℝ) 1 := ⟨hp, by change 0 ≤ p.2 - ⌊p.2⌋; linarith [Int.floor_le p.2], by change p.2 - ⌊p.2⌋ ≤ 1; linarith [Int.lt_floor_add_one p.2]⟩
  obtain ⟨h3, h4⟩ := hAW (show (i, (p.1, p.2 - k)) ∈ A ×ˢ W from ⟨hi, subset_of_mem_nhdsSet hW hq⟩)
  have per : ∀ {g : ℝ × ℝ → V}, (∀ s t, g (s, t + 1) = g (s, t)) → (fun x => g (x + ((0 : ℝ), -(k : ℝ)))) = g := fun {g} hg => funext fun x => by
    have h5 : Function.Periodic (fun t => g (x.1, t)) 1 := fun t => hg x.1 t
    have h6 := h5.sub_int_mul_eq k (x := x.2)
    rw [mul_one] at h6
    exact (congrArg g (Prod.ext (add_zero _) (sub_eq_add_neg _ _).symm)).trans h6
  have ep : (p.1, p.2 - k) = p + ((0 : ℝ), -(k : ℝ)) := Prod.ext (add_zero _).symm (sub_eq_add_neg _ _)
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← per (hf i)]
    have h5 : ContDiffAt ℝ ∞ (f i) (p + ((0 : ℝ), -(k : ℝ))) := ep ▸ h3
    exact h5.comp p (contDiffAt_id.add contDiffAt_const)
  · have h5 := h4 j hj
    have h6 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun x => f i x - f₀ x) j ((0 : ℝ), -(k : ℝ)) p
    rw [per (g := fun x => f i x - f₀ x) fun s t => by rw [hf, hf₀]] at h6
    rw [h6, ← ep]; exact h5

/-! ## 2. The maps on `S` -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {I : Type} [Fintype I] {X : I → NodalSurface 0}
  {𝒟 : ∀ c, SmallDiskStructure (X c)} {B : BuildingData H (NodedSurface.sigma X)} {P F₀ : Set (NodedSurface.sigma X).S}
  {𝒰 : Ultrafilter ℕ} {Z : ℕ → I → NodalSurface 0} {Φ : ∀ c, Degeneration 𝒰 (𝒟 c) fun n => Z n c} {Bn : ∀ n, BuildingData H (NodedSurface.sigma (Z n))}
  {Λ : GeometricLim Φ B Bn} {𝓕 : BuildingFamily B P F₀} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace DomRep

variable (R : DomRep Λ 𝓕)

omit [T2Space Q] in
/-- The floor is constant on the discs. -/
theorem floor_strip (hB : B.IsShape) {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    B.floor ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) = B.floor z := by
  obtain ⟨-, ht⟩ := 𝓕.𝔅.isHolChart hz
  have hw : expPolar p ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar]; exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  have hpre : IsPreconnected ((𝓕.𝔅.chart z).symm '' closedBall (0 : ℂ) 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝓕.𝔅.chart z).continuousOn_symm.mono ht)
  exact hB.floor_const.apply_eq_of_isPreconnected hpre ⟨_, hw, rfl⟩ (𝓕.𝔅.mem_disc hz)

/-- The maps read on `S`, along the cylinder at `z`. -/
theorem readS_strip (hB : B.IsShape) {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts) {V : Type} (Ψ : Q → V) (i : ℕ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    R.readS Ψ i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) = (R.cylA i z p, Ψ (R.cylU i z p)) := by
  rw [readS, floor_strip hB hz hp]; rfl

variable (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hBn : ∀ n, (Bn n).IsBuilding 3 (δ.δ 0).δ)
  (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
  (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v))
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ψ : Q → V} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Ψ)
include h𝒰 hB hBn hh₀ hh hΨ

/-- **The maps of the `B_n` converge with all derivatives** at the points which are neither punctures nor nodal points. -/
theorem smoothConvAt_readS {y : (NodedSurface.sigma X).S} (hy : y ∉ B.punct) (hy' : y ∉ (NodedSurface.sigma X).nodalPts) :
    SmoothConvAt E2 (ℝ × V) 𝒰 (R.readS Ψ) (fun y => (B.a y, Ψ (B.u y))) y := by
  obtain ⟨c, q⟩ := y
  obtain ⟨h3, h4⟩ := R.smoothConv (J := J) h𝒰 hB hBn hh₀ hh (fun h => hy' (mem_nodalPts_sigma.2 h)) hy
  have h5 := smoothConvAt_prodMk h3 (SmoothConvAt.comp (f₂ := fun _ => Ψ) (g₂ := Ψ) (smoothConvAt_const (Eventually.of_forall fun q => hΨ q)) h4)
  refine smoothConvAt_sigma (h5.congr ?_ (Eventually.of_forall fun _ => rfl))
  filter_upwards [eventually_snd (l := (𝒰 : Filter ℕ)) ((continuous_piece (X := X) c).continuousAt.eventually (hB.isShape.floor_const.eventually_eq (inc X c q)))] with ⟨n, z⟩ hz
  change ((Bn n).a (inc (Z n) c (R.pt n c z)) - Λ.s (B.floor (inc X c z)) n, _) = _
  rw [hz]; rfl

/-- **Convergence in the polar coordinates of a disc**, also on a margin. -/
theorem exists_strip_conv {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts) : ∃ η, 0 < η ∧ ∀ p : ℝ × ℝ, -η < p.1 →
    PointJetConv ⊤ 𝒰 (fun i p => R.readS Ψ i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p))
      (fun p => (B.a ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p), Ψ (B.u ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)))) p := by
  have hz' : z ∈ (endSystem δ hB).pts := (mem_pts_iff hB).2 hz
  obtain ⟨η, hη, h⟩ := (𝓕.𝔅.isDisk hB hz').exists_margin
  refine ⟨η, hη, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := h p hp
  have h3 : (NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p ∉ B.punct ∧ (NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p ∉ (NodedSurface.sigma X).nodalPts := not_or.1 fun h => h2 ((mem_pts_iff hB).2 h)
  have h4 : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z)) q := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    exact (holStrip_polar (𝓕.𝔅.isHolChart hz).1 (h q hq).1).1
  exact smoothConvAt_iff_pointJetConv.1 ((R.smoothConvAt_readS h𝒰 hB hBn hh₀ hh hΨ h3.1 h3.2).comp (smoothConvAt_const h4))

/-- **Uniform convergence on bounded parts of a cylinder.** -/
theorem eventually_strip_uniform {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts) {S : Set ℝ} (hS : IsCompact S) (hS0 : ∀ s ∈ S, 0 ≤ s) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (𝒰 : Filter ℕ), ∀ p : ℝ × ℝ, p.1 ∈ S → ∀ j ≤ N, ‖iteratedFDeriv ℝ j (fun p => R.readS Ψ i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) -
      (B.a ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p), Ψ (B.u ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p)))) p‖ ≤ ε := by
  obtain ⟨η, hη, h⟩ := R.exists_strip_conv h𝒰 hB hBn hh₀ hh hΨ hz
  filter_upwards [eventually_uniform hS (fun p hp => h p (by linarith [hS0 p.1 hp])) (fun i s t => by rw [NodedSurface.polar_add_one]) (fun s t => by rw [NodedSurface.polar_add_one]) N hε] with i hi p hp using (hi p hp).2

end DomRep

/-! ## 3. Convergence in `H³` on bounded parts -/

namespace DomRep

variable (R : DomRep Λ 𝓕)

/-- **Convergence in `H³` on every bounded part of the half-cylinder at `z`.** -/
theorem locTendsto_strip (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (hB : B.IsBuilding 3 (δ.δ 0).δ) (hBn : ∀ n, (Bn n).IsBuilding 3 (δ.δ 0).δ)
    (hh₀ : ∀ x ∉ B.punct, x ∉ (NodedSurface.sigma X).nodalPts → ∀ v, (NodedSurface.sigma X).tmap B.a B.u x ((NodedSurface.sigma X).j.J x v) = J.Jtilde (B.u x) ((NodedSurface.sigma X).tmap B.a B.u x v))
    (hh : ∀ n, ∀ x ∉ (Bn n).punct, x ∉ (NodedSurface.sigma (Z n)).nodalPts → ∀ v, (NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x ((NodedSurface.sigma (Z n)).j.J x v) =
      J.Jtilde ((Bn n).u x) ((NodedSurface.sigma (Z n)).tmap (Bn n).a (Bn n).u x v))
    {N : ℕ} {Ψ : Q → RN N} (hΨ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N) ∞ Ψ) {z : (NodedSurface.sigma X).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma X).nodalPts)
    {d : ℝ} {X' : Type} [NormedAddCommGroup X'] {ev : X' → ℝ × ℝ → Tgt N} (hX : HalfEv d ev (𝒰 : Filter ℕ)) {S : ℝ × ℝ → Tgt N} (hS : ContDiff ℝ ∞ S) (hSp : ∀ s t, S (s, t + 1) = S (s, t)) {h₀ : X'}
    (h0 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ((B.a ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p), Ψ (B.u ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p))) : Tgt N) = S p + ev h₀ p) :
    LocTendsto ev (𝒰 : Filter ℕ) (fun i p => R.readS Ψ i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) - S p) h₀ := fun ℓ => by
  obtain ⟨η, hη, h⟩ := R.exists_strip_conv h𝒰 hB hBn hh₀ hh hΨ hz
  set W : ℕ → ℝ × ℝ → Tgt N := fun i p => R.readS Ψ i ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p) with hW
  set W₀ : ℝ × ℝ → Tgt N := fun p => (B.a ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p), Ψ (B.u ((NodedSurface.sigma X).polar (𝓕.𝔅.chart z) p))) with hW₀
  have p1 : ∀ i s t, W i (s, t + 1) = W i (s, t) := fun i s t => by simp only [hW, NodedSurface.polar_add_one]
  have p2 : ∀ s t, W₀ (s, t + 1) = W₀ (s, t) := fun s t => by simp only [hW₀, NodedSurface.polar_add_one]
  have hsub : Ioo (-(η / 2)) (ℓ + η / 2) ⊆ Icc (-(η / 2)) (ℓ + η / 2) := Ioo_subset_Icc_self
  have key : ∀ ε, 0 < ε → ∀ᶠ i in (𝒰 : Filter ℕ), ∀ p : ℝ × ℝ, p.1 ∈ Icc (-(η / 2)) (ℓ + η / 2) → ContDiffAt ℝ ∞ (W i) p ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun x => W i x - W₀ x) p‖ ≤ ε :=
    fun ε hε => eventually_uniform isCompact_Icc (fun p hp => h p (by linarith [hp.1])) p1 p2 3 hε
  obtain ⟨g, g₀, h1, h2, h3⟩ := hX.window (f := fun i p => W i p - S p) (f₀ := fun p => W₀ p - S p) (ℓ := ℓ) (η := η / 2) (by linarith)
    ((key 1 one_pos).mono fun i hi => ⟨fun p hp => ((hi p (hsub hp.1)).1.sub hS.contDiffAt).contDiffWithinAt, fun s t _ => by rw [p1, hSp]⟩)
    ⟨fun p hp => ((h p (by linarith [hp.1.1])).smooth_lim.self_of_nhds.sub hS.contDiffAt).contDiffWithinAt, fun s t _ => by rw [p2, hSp]⟩
    fun ε hε => (key ε hε).mono fun i hi j hj p hp => by
      have e : (fun x => W i x - S x - (W₀ x - S x)) = fun x => W i x - W₀ x := funext fun x => sub_sub_sub_cancel_right _ _ _
      rw [e]; exact (hi p (hsub hp)).2 j hj
  exact ⟨g, g₀, h1, h2, fun p hp hp' => by rw [h3 p hp hp', show W₀ p = _ from h0 p hp, add_sub_cancel_left]⟩

end DomRep

end SFT
