import SFT.Building.PreUniformizer
import GWMemoir.P1Prop23
import GWMemoir.General.TopologyFromTransitions

/-!
# The closure of the image of a chart at a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 10; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (weak limits) and
Theorem 3.22; blueprint for the stable buildings, 13.2.

Every point `p₀` of the parameter set `O` of a chart has a neighbourhood `V` with `cl [Ψ(V)] ⊂ [Ψ(O)]`. A sequence in a ball about `p₀` has a limit `q` only in the weak topology of level `0`; the maps then
converge uniformly, and the finitely many parameters converge. This is all that the convergence of the glued buildings requires (`GlueTendsto`).

* `EndSystem.exists_compact_lower`, **`EndSystem.tendsto_ev_of_weak`**: the inclusion `H^{3,w₀} → H^{2,w₀/2}` of the spaces of maps is compact; so weakly convergent bounded sequences converge uniformly.
  `EndSystem.weakLimits_sp`: bounded sequences have weak limits.
* **`exists_weak_limit`**: the same for the parameters `((r, a, ũ), v)`; the limit lies in the same closed ball.
* `GlueTendsto.anchorLevel`, `GlueTendsto.sat`, **`GlueTendsto.glueMap_mem`**: the levels, the constraints and the condition that the glued map has values in `ℝ × Q` pass to the limit.
* `glueBuilding_tau`: the glued buildings of `x` and `τ(x)` are isomorphic.
* **`ChartData.retr_eq_tau`**: if the limit `q` lies in the domain of the retraction `ρ` onto `O`, then `ρ(q) = τ(q)`. It is not needed whether `τ(q) = q`: the point of `O` is `ρ(q)`, and its glued
  building is the one of `q`.
* **`ChartData.exists_closed_nhds`** (13.2) and **`imageClosed_buildingUniformizers`**, in the form of the field `imageClosed` of `GWMemoir.General.PolyfoldData`.
* `exists_closed_nhds_ellipsoid`: an example over the ellipsoid, with a sequence of buildings of height one which converges to a building of height two.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric MeasureTheory
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

/-! ## 1. Weak limits in the spaces of maps -/

namespace EndSystem

variable {X : NodedSurface} (W : EndSystem X)

/-- The same points with the weights `w₀/2 < w₀ < w₁ < …`. -/
def lower : EndSystem X where
  Γ := W.Γ
  D := W.D
  finite := W.finite
  sub := W.sub
  disj := W.disj
  w m x := match m with
    | 0 => W.w 0 x / 2
    | m + 1 => W.w m x
  pos x := half_pos (W.pos x)
  mono x := strictMono_nat_of_lt_succ fun m => match m with
    | 0 => half_lt_self (W.pos x)
    | m + 1 => W.mono x (Nat.lt_succ_self m)
  lt m x := match m with
    | 0 => (half_lt_self (W.pos x)).trans (W.lt 0 x)
    | m + 1 => W.lt m x

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The maps of class `H³` with weights `w₀` are the maps of level `1` for the regularity `2` and the weights `w₀/2 < w₀ < …`. -/
theorem maps_lower : W.lower.maps F 2 le_rfl 1 = W.maps F 3 (by norm_num) 0 := rfl

/-- **The inclusion `H^{3,w₀} → H^{2,w₀/2}` is compact**: a compact operator which does not change the maps. -/
theorem exists_compact_lower : ∃ T : (W.sp F 3 (by norm_num)) 0 →L[ℝ] (W.lower.sp F 2 le_rfl) 0, IsCompactOperator T ∧
    ∀ v y, W.lower.ev F le_rfl 0 y (T v) = W.ev F (by norm_num) 0 y v := by
  let e : (W.sp F 3 (by norm_num)) 0 ≃ₗ[ℝ] (W.lower.sp F 2 le_rfl) 1 := (W.fnEquiv F 3 (by norm_num) 0).trans (W.lower.fnEquiv F 2 le_rfl 1).symm
  have he : ∀ v y, W.lower.ev F le_rfl 1 y (e v) = W.ev F (by norm_num) 0 y v := fun v y =>
    congrFun (congrArg Subtype.val ((W.lower.fnEquiv F 2 le_rfl 1).apply_symm_apply (W.fnEquiv F 3 (by norm_num) 0 v))) y
  have hg : ∀ (u : ℕ → (W.sp F 3 (by norm_num)) 0) (x : (W.sp F 3 (by norm_num)) 0) (y : (W.lower.sp F 2 le_rfl) 1), Tendsto u atTop (𝓝 x) →
      Tendsto (e.toLinearMap ∘ u) atTop (𝓝 y) → y = e.toLinearMap x := fun u x y hu hy => by
    refine ev_injective fun z => ?_
    have h1 := (((W.lower.ev F le_rfl 1 z).continuous.tendsto y).comp hy)
    have h2 := (((W.ev F (ℓ := 3) (by norm_num) 0 z).continuous.tendsto x).comp hu)
    exact (tendsto_nhds_unique h1 (h2.congr fun n => (he (u n) z).symm)).trans (he x z).symm
  let T₁ : (W.sp F 3 (by norm_num)) 0 →L[ℝ] (W.lower.sp F 2 le_rfl) 1 := ContinuousLinearMap.ofSeqClosedGraph (g := e.toLinearMap) @hg
  refine ⟨((W.lower.sp F 2 le_rfl).incl 0).comp T₁, ((W.lower.sp F 2 le_rfl).incl_isCompactOperator 0).comp_clm T₁, fun v y => ?_⟩
  exact (congrFun (W.lower.fnEquiv_incl F 2 le_rfl 0 (T₁ v)) y).trans (he v y)

variable {W F}

/-- **Weakly convergent bounded sequences converge uniformly**: `h_n(q_n) → h(p)` for `q_n → p`. -/
theorem tendsto_ev_of_weak {l : Ultrafilter ℕ} {v : ℕ → (W.sp F 3 (by norm_num)) 0} {w : (W.sp F 3 (by norm_num)) 0} {C : ℝ} (hC : ∀ n, ‖v n‖ ≤ C)
    (hw : ∀ f : (W.sp F 3 (by norm_num)) 0 →L[ℝ] ℝ, Tendsto (fun n => f (v n)) l (𝓝 (f w))) {p : X.S} {q : ℕ → X.S} (hq : Tendsto q l (𝓝 p)) :
    Tendsto (fun n => W.ev F (ℓ := 3) (by norm_num) 0 (q n) (v n)) l (𝓝 (W.ev F (by norm_num) 0 p w)) := by
  obtain ⟨T, hT, h1⟩ := W.exists_compact_lower F
  have h2 := p1pq_compact_strong hT hC hw
  obtain ⟨C', hC'⟩ := W.lower.exists_bound F 2 le_rfl 0
  have h3 : Tendsto (fun n => W.lower.ev F le_rfl 0 (q n) (T (v n) - T w)) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => C' * ‖T (v n) - T w‖) (fun n => hC' _ _) ?_
    have h4 := (h2.sub_const (T w)).norm.const_mul C'
    simpa using h4
  have h5 := h3.add (((mem_maps.1 (ev_mem w)).1.tendsto p).comp hq)
  rw [zero_add] at h5
  refine h5.congr fun n => ?_
  rw [map_sub, h1, h1]
  exact sub_add_cancel _ _

/-- **Bounded sequences in the space of the maps have weak limits.** -/
theorem weakLimits_sp (l : Ultrafilter ℕ) : P1pqWL l ((W.sp F 3 (by norm_num)) 0) :=
  p1pq_WL_pi fun _ => p1pq_WL_sub (p1pq_WL_prod (p1pq_WL_pi fun a => p1pq_WL_H 3 (Neck.δ_nonneg (W.cov.wt a) (W.cov.wt_zero a) (W.cov.wt_mono a) 0))
    (p1pq_WL_pi fun _ => p1pq_WL_real)) _ ((W.cov.blocks 3).isClosed_levelSub (W.cov.isScSubspace_sub (by norm_num)).isClosed 0)

end EndSystem

theorem weakLimits_finite (l : Ultrafilter ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] : P1pqWL l V := fun x R hR => by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨z, -, hz⟩ := p1pq_lim_of_mem (l := l) (isCompact_closedBall (0 : V) R) (f := x) fun n => mem_closedBall_zero_iff.2 (hR n)
  exact ⟨z, fun f => (f.continuous.tendsto z).comp hz⟩

/-- Weak convergence in a finite-dimensional quotient is convergence. -/
theorem tendsto_finite_of_weak {l : Ultrafilter ℕ} {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (T : G →L[ℝ] V)
    {x : ℕ → G} {y : G} {R : ℝ} (hR : ∀ n, ‖x n‖ ≤ R) (h : ∀ f : G →L[ℝ] ℝ, Tendsto (fun n => f (x n)) l (𝓝 (f y))) : Tendsto (fun n => T (x n)) l (𝓝 (T y)) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  exact p1pq_compact_strong (isCompactOperator_id.comp_clm T) hR h

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Limits

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ}
  {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- **Weak limits of parameters**: a sequence `(p_n, v_n)`, `p_n = (r_n, a_n, ũ_n)`, in a closed ball has a limit in the closed ball, in the sense that the finitely many parameters converge and that
the maps converge uniformly. -/
theorem exists_weak_limit (l : Ultrafilter ℕ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (p : ℕ → ((GSp δ hB N).prod (ScBanach.const V)) 0)
    (p₀ : ((GSp δ hB N).prod (ScBanach.const V)) 0) {C : ℝ} (hC : ∀ n, ‖p n - p₀‖ ≤ C) :
    ∃ q : ((GSp δ hB N).prod (ScBanach.const V)) 0, ‖q - p₀‖ ≤ C ∧ GlueTendsto l (fun n => (p n).1) q.1 ∧ Tendsto (fun n => (p n).2) l (𝓝 q.2) := by
  let _ := hB.fintypeFree
  have hw : P1pqWL l (((GSp δ hB N).prod (ScBanach.const V)) 0) :=
    p1pq_WL_prod (p1pq_WL_prod (weakLimits_finite l _) (p1pq_WL_prod (weakLimits_finite l _) (p1pq_WL_prod (weakLimits_finite l (NPar B)) (EndSystem.weakLimits_sp l)))) (weakLimits_finite l V)
  obtain ⟨z, hz⟩ := hw (fun n => p n - p₀) C hC
  have hR : ∀ n, ‖p n‖ ≤ C + ‖p₀‖ := fun n => by
    have h1 := norm_add_le (p n - p₀) p₀
    rw [sub_add_cancel] at h1
    linarith [hC n]
  have hq : ∀ f : ((GSp δ hB N).prod (ScBanach.const V)) 0 →L[ℝ] ℝ, Tendsto (fun n => f (p n)) l (𝓝 (f (z + p₀))) := fun f => by
    have h1 := (hz f).add_const (f p₀)
    rw [← map_add] at h1
    refine h1.congr fun n => ?_
    rw [← map_add, sub_add_cancel]
  refine ⟨z + p₀, by rw [add_sub_cancel_right]; exact p1pq_weak_norm hC hz, ⟨?_, ?_, ?_, fun y q hy => ?_⟩, ?_⟩
  · exact tendsto_finite_of_weak ((ContinuousLinearMap.fst ℝ (Fin B.top → ℝ) ((FloorNode B → ℂ) × (ZSp δ hB N) 0)).comp (ContinuousLinearMap.fst ℝ ((GSp δ hB N) 0) V)) hR hq
  · exact tendsto_finite_of_weak ((ContinuousLinearMap.fst ℝ (FloorNode B → ℂ) ((ZSp δ hB N) 0)).comp
      ((ContinuousLinearMap.snd ℝ (Fin B.top → ℝ) ((FloorNode B → ℂ) × (ZSp δ hB N) 0)).comp (ContinuousLinearMap.fst ℝ ((GSp δ hB N) 0) V))) hR hq
  · exact tendsto_finite_of_weak ((ContinuousLinearMap.fst ℝ (NPar B) (((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0)).comp ((ContinuousLinearMap.snd ℝ (FloorNode B → ℂ) ((ZSp δ hB N) 0)).comp
      ((ContinuousLinearMap.snd ℝ (Fin B.top → ℝ) ((FloorNode B → ℂ) × (ZSp δ hB N) 0)).comp (ContinuousLinearMap.fst ℝ ((GSp δ hB N) 0) V)))) hR hq
  · let T : ((GSp δ hB N).prod (ScBanach.const V)) 0 →L[ℝ] ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0 :=
      (ContinuousLinearMap.snd ℝ (NPar B) (((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) 0)).comp ((ContinuousLinearMap.snd ℝ (FloorNode B → ℂ) ((ZSp δ hB N) 0)).comp
      ((ContinuousLinearMap.snd ℝ (Fin B.top → ℝ) ((FloorNode B → ℂ) × (ZSp δ hB N) 0)).comp (ContinuousLinearMap.fst ℝ ((GSp δ hB N) 0) V)))
    exact EndSystem.tendsto_ev_of_weak (v := fun n => T (p n)) (w := T (z + p₀)) (C := ‖T‖ * (C + ‖p₀‖)) (fun n => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hR n) (norm_nonneg _)))
      (fun f => hq (f.comp T)) hy
  · exact tendsto_finite_of_weak (ContinuousLinearMap.snd ℝ ((GSp δ hB N) 0) V) hR hq

variable {ι : Type} {𝒰 : Ultrafilter ι} {x : ι → (GSp δ hB N) 0} {x₀ : (GSp δ hB N) 0} {𝔅 : BuildingDisks B} {L : BaseLoops B N}

/-- The levels at the anchors converge. -/
theorem GlueTendsto.anchorLevel (h : GlueTendsto 𝒰 x x₀) (𝔅 : BuildingDisks B) (L : BaseLoops B N) {A : Anchors B} (hA : ∀ i, ∀ y ∈ A.Υ i, y ∉ B.punct) (i : Fin (B.top + 1)) :
    Tendsto (fun n => SFT.anchorLevel 𝔅 L hB A (x n).2.2 i) 𝒰 (𝓝 (SFT.anchorLevel 𝔅 L hB A x₀.2.2 i)) :=
  (tendsto_finsetSum _ fun y hy => (continuous_fst.tendsto _).comp (h.mapOf 𝔅 L (hA i y hy) tendsto_const_nhds)).const_mul _

/-- **The constraints are closed**: if the `x_n` satisfy them and the limit lies in the domain of `κ`, then the limit satisfies them. -/
theorem GlueTendsto.sat (h : GlueTendsto 𝒰 x x₀) {A : Anchors B} (hA : ∀ i, ∀ y ∈ A.Υ i, y ∉ B.punct) {ℛ : RN N → RN N} {K : Constraints (E := E) 𝔅 A L.emb ℛ} (h₀ : x₀.2.2 ∈ K.dom L hB)
    (hs : ∀ n, K.Sat L hB (x n).2.2) : K.Sat L hB x₀.2.2 := fun z hz => by
  have h1 := h.mapOf 𝔅 L (K.notMem_punct hz (K.self_mem hz)) tendsto_const_nhds
  have h2 := h.anchorLevel 𝔅 L hA (flo hB z)
  have h3 : (SFT.mapOf δ 𝔅 L hB x₀.2.2 z).2 ∈ (K.type z).C.ψ.source := (h₀ z hz z (K.self_mem hz)).1
  refine ⟨h3, ?_, ?_⟩
  · have h4 := ((K.type z).C.pr.continuous.tendsto _).comp (((K.type z).C.ψ.continuousAt h3).tendsto.comp ((continuous_snd.tendsto _).comp h1))
    exact tendsto_nhds_unique (h4.congr fun n => (hs n z hz).2.1) tendsto_const_nhds
  · have h4 := ((K.type z).contDiff_dev.continuous.tendsto ((SFT.mapOf δ 𝔅 L hB x₀.2.2 z).1, SFT.anchorLevel 𝔅 L hB A x₀.2.2 (flo hB z))).comp (((continuous_fst.tendsto _).comp h1).prodMk_nhds h2)
    exact tendsto_nhds_unique (h4.congr fun n => (hs n z hz).2.2) tendsto_const_nhds

/-- **The values of the glued maps are closed**: if the glued maps of the `x_n` have values in `ℝ × Q`, `Q` compact, then so does the glued map of the limit. -/
theorem GlueTendsto.glueMap_mem [CompactSpace Q] {β : ℝ → ℝ} (hβ : IsCutoff β) (h : GlueTendsto 𝒰 x x₀) (h₀ : x₀ ∈ glueDom hB) (hx : ∀ n, x n ∈ glueDom hB)
    {k₀ : ∀ c, AlmostComplexStructure E2 (Y c).S} {hk₀ : ∀ c, (𝔅.𝒟 c).AgreesOn (k₀ c)} {kk : ι → ∀ c, AlmostComplexStructure E2 (Y c).S} {hkk : ∀ n c, (𝔅.𝒟 c).AgreesOn (kk n c)}
    (hv : ∀ᶠ n in 𝒰, ∀ ζ ∉ (glueBuilding β 𝔅 L (hkk n) (x n)).punct, (SFT.glueMap β 𝔅 L (hkk n) (x n) ζ).2 ∈ range L.emb) :
    ∀ ζ ∉ (glueBuilding β 𝔅 L hk₀ x₀).punct, (SFT.glueMap β 𝔅 L hk₀ x₀ ζ).2 ∈ range L.emb := by
  have hcl : IsClosed (range L.emb) := (isCompact_range L.embedding.continuous).isClosed
  have key : ∀ c, ∀ p ∈ (𝔅.𝒟 c).dom (SFT.gluePar x₀ c), p ∉ General.nodalPts (Y c) → (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∉ B.punct →
      (SFT.glueMap β 𝔅 L hk₀ x₀ (MultiDisks.proj 𝔅.𝒟 (SFT.gluePar x₀) hk₀ ⟨c, p⟩)).2 ∈ range L.emb := fun c p hp hn hpu => by
    have h1 := h.glueMap (L := L) (hk₀ := hk₀) (hkk := hkk) hβ h₀ hx hp hn hpu tendsto_const_nhds (e := flo hB ⟨c, p⟩) rfl
    refine hcl.mem_of_tendsto (f := fun n => (SFT.glueMap β 𝔅 L (hkk n) (x n) (MultiDisks.proj 𝔅.𝒟 (SFT.gluePar (x n)) (hkk n) ⟨c, p⟩)).2) (b := (𝒰 : Filter ι)) (((continuous_snd.tendsto _).comp h1 :)) ?_
    filter_upwards [hv, General.mem_dom_of_tendsto (h.gluePar h₀ hx c) tendsto_const_nhds hp hn] with n a b
    exact a _ fun h2 => hpu ((glueBuilding_mem_punct (hx n) b).1 h2)
  intro ζ hζ
  obtain ⟨⟨c, p⟩, hp, rfl⟩ := MultiDisks.exists_rep hk₀ ζ
  have hpu : (⟨c, p⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := fun h2 => hζ ((glueBuilding_mem_punct h₀ hp).2 h2)
  by_cases hn : p ∉ General.nodalPts (Y c)
  · exact key c p hp hn hpu
  push Not at hn
  have h0 : (SFT.gluePar x₀ c).at' ⟨p, hn⟩ = 0 := (SmallDiskStructure.nodal_mem_dom_iff (⟨p, hn⟩ : nodalPts (Y c))).1 hp
  have hcore : ∀ q ∈ (𝔅.𝒟 c).disk ⟨p, hn⟩ 1, (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∈ MultiDisks.core 𝔅.𝒟 (SFT.gluePar x₀) := fun q hq =>
    MultiDisks.disc_subset_core (x := ⟨p, hn⟩) h0 ⟨q, SmallDiskStructure.disk_subset_cdisk _ _ hq, rfl⟩
  have e1 : ∀ q ∈ (𝔅.𝒟 c).disk ⟨p, hn⟩ 1, (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∉ B.punct →
      (SFT.glueMap β 𝔅 L hk₀ x₀ (MultiDisks.proj 𝔅.𝒟 (SFT.gluePar x₀) hk₀ ⟨c, q⟩)).2 = (SFT.mapOf δ 𝔅 L hB x₀.2.2 ⟨c, q⟩).2 := fun q hq hq' => by
    rw [glueMap_core 𝔅 L hk₀ hβ x₀ (hcore q hq), shiftedMap_apply 𝔅 L x₀ hq']; rfl
  have hD : (𝔅.𝒟 c).disk ⟨p, hn⟩ 1 ∈ 𝓝 p := ((𝔅.𝒟 c).isOpen_disk ⟨p, hn⟩ 1).mem_nhds ((𝔅.𝒟 c).self_mem_disk ⟨p, hn⟩ one_pos)
  have hc : Tendsto (fun q : (Y c).S => (SFT.mapOf δ 𝔅 L hB x₀.2.2 ⟨c, q⟩).2) (𝓝[≠] p) (𝓝 (SFT.mapOf δ 𝔅 L hB x₀.2.2 ⟨c, p⟩).2) := by
    have h1 : Tendsto (fun q : (Y c).S => ((x₀.2.2, ⟨c, q⟩) : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S)) (𝓝 p) (𝓝 (x₀.2.2, ⟨c, p⟩)) :=
      tendsto_const_nhds.prodMk_nhds ((continuous_sigmaMk (σ := fun c => (Y c).S) (i := c)).tendsto p)
    exact (continuous_snd.tendsto _).comp (((continuousAt_mapOf (𝔅 := 𝔅) (L := L) hB hpu x₀.2.2).tendsto.comp h1).mono_left nhdsWithin_le_nhds)
  rw [e1 p (mem_of_mem_nhds hD) hpu]
  have := neBot_punctured p
  refine hcl.mem_of_tendsto hc ?_
  have h2 : ∀ᶠ q in 𝓝 p, (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∉ B.punct := ((continuous_sigmaMk (σ := fun c => (Y c).S) (i := c)).tendsto p).eventually (hB.finite_punct.isClosed.isOpen_compl.mem_nhds hpu)
  have h3 : ∀ᶠ q in 𝓝[≠] p, q ∉ General.nodalPts (Y c) := by
    have h4 : (General.nodalPts (Y c) \ {p})ᶜ ∈ 𝓝 p := ((Set.toFinite (General.nodalPts (Y c))).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with q a b c using a ⟨c, b⟩
  filter_upwards [nhdsWithin_le_nhds hD, nhdsWithin_le_nhds h2, h3] with q a b d
  rw [← e1 q a b]
  exact key c q (MultiDisks.core_subset_dom (hcore q a)) d b

/-- Two glued data with equal gluing parameters, whose maps agree off the punctures. -/
theorem glue_congr [T2Space Q] {𝒟 : MultiDisks Y} (B₀ : BuildingData H (NodedSurface.sigma Y)) {a a' : MultiPar Y} (e : a' = a) {r : Fin B₀.top → ℝ} {k : ∀ c, AlmostComplexStructure E2 (Y c).S}
    (hk : ∀ c, (𝒟 c).AgreesOn (k c)) {f : (𝒟.glued a hk).S → ℝ} {u : (𝒟.glued a hk).S → Q} {f' : (𝒟.glued a' hk).S → ℝ} {u' : (𝒟.glued a' hk).S → Q}
    (h : ∀ q ∈ 𝒟.dom a, 𝒟.proj a hk q ∉ (B₀.glue 𝒟 a r hk f u).punct → f' (𝒟.proj a' hk q) = f (𝒟.proj a hk q) ∧ u' (𝒟.proj a' hk q) = u (𝒟.proj a hk q)) {κ : ℕ} {δ' : OrbitsStar H → ℝ}
    (hδ : ∀ o, 0 ≤ δ' o) (hb : (B₀.glue 𝒟 a' r hk f' u').IsBuilding κ δ') :
    (B₀.glue 𝒟 a r hk f u).IsBuilding κ δ' ∧ ∃ F : (𝒟.glued a hk).Iso (𝒟.glued a' hk), (B₀.glue 𝒟 a r hk f u).Rel ((B₀.glue 𝒟 a' r hk f' u').pull F) := by
  subst e
  have key : ∀ ζ ∉ (B₀.glue 𝒟 a' r hk f u).punct, f' ζ = f ζ ∧ u' ζ = u ζ := fun ζ hζ => by
    obtain ⟨q, hq, rfl⟩ := MultiDisks.exists_rep hk ζ
    exact h q hq hζ
  have r1 : (B₀.glue 𝒟 a' r hk f u).Rel (B₀.glue 𝒟 a' r hk f' u') :=
    ⟨rfl, rfl, rfl, rfl, rfl, fun ζ hζ => (key ζ hζ).2, 0, fun ζ hζ => (key ζ hζ).1.trans (add_zero _).symm⟩
  exact ⟨hb.congr hδ r1.symm rfl rfl, NodedSurface.Iso.refl _, by rw [BuildingData.pull_refl]; exact r1⟩

/-- **The glued buildings of `x` and `τ(x)` are isomorphic**, if the glued map of `x` has values in `ℝ × Q`; in particular, the first is a building if the second is one. -/
theorem glueBuilding_tau [T2Space Q] {β : ℝ → ℝ} {hβ : IsCutoff β} {x : (GSp δ hB N) 0} (hx : x ∈ tauDom hβ 𝔅 L hB) {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))
    (hv : ∀ ζ ∉ (glueBuilding β 𝔅 L hk x).punct, (glueMap β 𝔅 L hk x ζ).2 ∈ range L.emb) (hb : (glueBuilding β 𝔅 L hk (tau hβ 𝔅 L hB x)).IsBuilding 3 (δ.δ 0).δ) :
    ∃ h : (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ, Nonempty (Building.Iso (⟨_, _, h⟩ : Building H 3 (δ.δ 0).δ) ⟨_, _, hb⟩) := by
  have hx' := mem_glueDom_of_tauDom hx
  have hϑ : angleOf δ 𝔅 hB (tau hβ 𝔅 L hB x).2.2 = angleOf δ 𝔅 hB x.2.2 := by
    have h1 : ∀ z, ((ZSp.par (tauV hβ 𝔅 L hB x)).1 z).2.2.2 = ((ZSp.par x.2.2).1 z).2.2.2 := fun z => by rw [par_tauV]; rfl
    funext z z'
    simp only [angleOf, tau_v, h1]
  have hB₀ : withAngles δ B 𝔅 hB (tau hβ 𝔅 L hB x).2.2 = withAngles δ B 𝔅 hB x.2.2 := by rw [withAngles, withAngles, hϑ]
  have key : ∀ B₀ : BuildingData H (NodedSurface.sigma Y), ∀ e : B₀ = withAngles δ B 𝔅 hB x.2.2, ∀ r : Fin B₀.top → ℝ, HEq r x.1 →
      (B₀.glue 𝔅.𝒟 (gluePar (tau hβ 𝔅 L hB x)) r hk (fun ζ => (glueMap β 𝔅 L hk (tau hβ 𝔅 L hB x) ζ).1) (glueQ β 𝔅 L hk (tau hβ 𝔅 L hB x))).IsBuilding 3 (δ.δ 0).δ →
      (glueBuilding β 𝔅 L hk x).IsBuilding 3 (δ.δ 0).δ ∧ ∃ F, (glueBuilding β 𝔅 L hk x).Rel
        ((B₀.glue 𝔅.𝒟 (gluePar (tau hβ 𝔅 L hB x)) r hk (fun ζ => (glueMap β 𝔅 L hk (tau hβ 𝔅 L hB x) ζ).1) (glueQ β 𝔅 L hk (tau hβ 𝔅 L hB x))).pull F) := by
    rintro _ rfl r hr hb
    obtain rfl := eq_of_heq hr
    refine glue_congr _ (gluePar_tau hβ) hk (fun q hq hq' => ?_) (fun o => ((δ.δ 0).pos o).le) hb
    have h1 : q ∉ B.punct := fun h => hq' ((glueBuilding_mem_punct hx' hq).2 h)
    have h2 := glueAt_tau hβ hk (L := L) hx hq h1
    exact ⟨congrArg Prod.fst h2, glueQ_eq hk ((congrArg Prod.snd h2).trans (emb_glueQ hk (hv _ hq')).symm)⟩
  obtain ⟨h1, F, h2⟩ := key _ hB₀ x.1 HEq.rfl hb
  exact ⟨h1, ⟨Building.Iso.ofRel (α := ⟨_, _, h1⟩) (β := ⟨_, _, hb⟩) F h2⟩⟩

end Limits

/-! ## 3. The closure of the image of a chart -/

namespace ChartData

variable [T2Space Q] {X X' : ChartData δ}

theorem anchor_notMem : ∀ i, ∀ y ∈ X.A.Υ i, y ∉ X.B.punct := fun i y hy h => (X.anchor_spec i y hy).2 (BuildingData.punct_subset_special h)

theorem retr_apply (p : X.Sp 0) : X.retr p = (retG X.hβ X.R X.hB X.K (X.𝓕.sRet (L := X.L) X.hB X.A X.lam p).1, p.2) := rfl

/-- **The points of `O` satisfy closed conditions**, apart from the open one: let `q` be a limit of points of `O` in the weak sense, and let `q` lie in the domain of the retraction. Then the
retraction maps `q` to `τ(q)`; its glued building is the one of `q`. -/
theorem retr_eq_tau [CompactSpace Q] {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) {q : X.Sp 0} (hq : q ∈ X.retr.U) (h : GlueTendsto 𝒰 (fun n => (p n).1) q.1) :
    X.retr q ∈ X.O ∧ q.1 ∈ tauDom X.hβ X.𝓕.𝔅 X.L X.hB ∧ X.retr q = (tau X.hβ X.𝓕.𝔅 X.L X.hB q.1, q.2) ∧
      ∀ {k₀ : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk₀ : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k₀ c)), ∀ ζ ∉ (glueBuilding X.β X.𝓕.𝔅 X.L hk₀ q.1).punct, (glueMap X.β X.𝓕.𝔅 X.L hk₀ q.1 ζ).2 ∈ range X.L.emb := by
  have h1 : anchorLevel X.𝓕.𝔅 X.L X.hB X.A q.1.2.2 = X.lam := funext fun i =>
    tendsto_nhds_unique (h.anchorLevel X.𝓕.𝔅 X.L anchor_notMem i) (tendsto_const_nhds.congr fun n => (congrFun (level_eq (hp n)) i).symm)
  have h2 : X.𝓕.sRet (L := X.L) X.hB X.A X.lam q = q := X.𝓕.sRet_eq X.lam h1
  have h3 : q ∈ X.𝓕.mDom X.hβ X.R X.hB X.K X.U := by
    have h4 : X.𝓕.sRet (L := X.L) X.hB X.A X.lam q ∈ X.𝓕.mDom X.hβ X.R X.hB X.K X.U := hq
    rwa [h2] at h4
  have ht : q.1 ∈ tgtDom X.hβ X.𝓕.𝔅 X.R X.hB := h3.1.1.1
  have hd : q.1.2.2 ∈ X.K.dom X.L X.hB := h3.1.1.2
  have h5 : X.K.Sat X.L X.hB q.1.2.2 := h.sat anchor_notMem hd fun n => by
    have h6 := (mem_O_iff.1 (hp n)).1
    have h7 := Constraints.sat_kap h6.2.2.1
    rwa [h6.2.2.2.2] at h7
  have h6 : kapG X.L X.hB X.K q.1 = q.1 := by rw [kapG, Constraints.kap_eq_of_sat hd h5]
  have hv : ∀ {k₀ : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk₀ : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k₀ c)), ∀ ζ ∉ (glueBuilding X.β X.𝓕.𝔅 X.L hk₀ q.1).punct,
      (glueMap X.β X.𝓕.𝔅 X.L hk₀ q.1 ζ).2 ∈ range X.L.emb := fun hk₀ =>
    h.glueMap_mem X.hβ (mem_glueDom_of_tauDom ht.1.1) (fun n => mem_glueDom (hp n)) (hkk := fun n => X.𝓕.agrees_parO (p n)) (Eventually.of_forall fun n => mem_range (hp n))
  have hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (X.Y c).j := fun _ => SmallDiskStructure.agreesOn_j
  have h7 : tgt X.hβ X.𝓕.𝔅 X.R X.hB q.1 = tau X.hβ X.𝓕.𝔅 X.L X.hB q.1 := by
    have hx := ht.1.1
    rw [← tgt_tau hx]
    refine tgt_eq_self hk ⟨tau_mem hx, ?_, ?_⟩ (tau_tau hx) fun y hy hy' => ?_
    · rw [← tau_v, tau_tau hx]; exact ht.1.2.1
    · rw [tau_tau hx]; exact ht.1.2.2
    · rw [gluePar_tau] at hy
      rw [glueAt_tau X.hβ hk hx hy hy']
      exact hv hk _ fun h => hy' ((glueBuilding_mem_punct (mem_glueDom_of_tauDom hx) hy).1 h)
  refine ⟨⟨q, hq, rfl⟩, ht.1.1, ?_, hv⟩
  rw [retr_apply, h2, retG, (kap_tgt (hβ := X.hβ) X.anchorsOff hd).2, h6, h7]

/-- The parameters of the domains converge. -/
theorem tendsto_parO {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) {q q' : X.Sp 0} (hq' : q' ∈ X.O) (hqq : X.𝓕.famPar q' = X.𝓕.famPar q) (hd : q.1 ∈ glueDom X.hB)
    (h : GlueTendsto 𝒰 (fun n => (p n).1) q.1) (h' : Tendsto (fun n => (p n).2) 𝒰 (𝓝 q.2)) : Tendsto (fun n => X.𝓕.parO (p n)) 𝒰 (𝓝 (X.𝓕.parO q')) := by
  refine tendsto_pi_nhds.2 fun c => tendsto_subtype_rng.2 ?_
  have h1 : (X.𝓕.parO q' c).1 = X.𝓕.famPar q c := (optO_val _ ((goodAt hq').param c)).trans (congrFun hqq c)
  have h2 : ∀ n, (X.𝓕.parO (p n) c).1 = X.𝓕.famPar (p n) c := fun n => optO_val _ ((goodAt (hp n)).param c)
  rw [h1]
  simp only [h2]
  exact (tendsto_pi_nhds.2 fun e => h.glPar hd _).prodMk_nhds (((continuous_apply c).tendsto _).comp h')

/-- **Data for the gluing** from a sequence in `O` with a weak limit `q`; `q'` is a point of `O` with the same parameters `(ã, v)`. -/
theorem glueSeq_of_weak {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) {q q' : X.Sp 0} (hq' : q' ∈ X.O) (hqq : X.𝓕.famPar q' = X.𝓕.famPar q) (hd : q.1 ∈ glueDom X.hB)
    (h : GlueTendsto 𝒰 (fun n => (p n).1) q.1) (h' : Tendsto (fun n => (p n).2) 𝒰 (𝓝 q.2))
    (hv : ∀ ζ ∉ (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO q') q.1).punct, (glueMap X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO q') q.1 ζ).2 ∈ range X.L.emb) :
    GlueSeq X.β X.L 𝒰 (X.𝓕.agrees_parO q') (fun n => X.𝓕.agrees_parO (p n)) (fun n => (p n).1) q.1 where
  tendsto := h
  mem₀ := hd
  mem n := mem_glueDom (hp n)
  charts c := chartsConverge_of_tendsto (by
    have h3 : Continuous fun o : X.𝓕.T.Par => (o c).1.2 := continuous_snd.comp (continuous_subtype_val.comp (continuous_apply c))
    exact ((X.𝓕.S.G c).𝔡.smooth _ ((X.𝓕.T.F c).v_mem (X.𝓕.parO q' c))).continuousAt.tendsto.comp ((h3.tendsto _).comp (tendsto_parO hp hq' hqq hd h h')))
  free n z hz p' hp' := X.𝓕.free_agrees z hz p'.1 p'.2 (image_mono ball_subset_closedBall hp') _ ((X.𝓕.T.F p'.1).v_mem (X.𝓕.parO (p n) p'.1))
  val₀ := hv
  val := Eventually.of_forall fun n => mem_range (hp n)

theorem glueSeq_of_tendsto {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) {q : X.Sp 0} (hq : q ∈ X.O) (h : Tendsto p 𝒰 (𝓝 q)) :
    GlueSeq X.β X.L 𝒰 (X.𝓕.agrees_parO q) (fun n => X.𝓕.agrees_parO (p n)) (fun n => (p n).1) q.1 :=
  glueSeq_of_weak hp hq rfl (mem_glueDom hq) (.of_tendsto ((continuous_fst.tendsto q).comp h)) ((continuous_snd.tendsto q).comp h) (mem_range hq)

/-- **The limits of isomorphic glued buildings**, for a weakly convergent sequence `p_n → q` in `O`, with `q` in the domain of the retraction `ρ`, and `p'_n → p'` in `O'`: if `Ψ(p_n) ≅ Ψ'(p'_n)` for
infinitely many `n`, then `Ψ(ρ(q)) ≅ Ψ'(p')`. -/
theorem exists_iso_of_weak [CompactSpace Q] {ι : Type} {𝒰 : Ultrafilter ι} {p : ι → X.Sp 0} (hp : ∀ n, p n ∈ X.O) {q : X.Sp 0} (hq : q ∈ X.retr.U) (h : GlueTendsto 𝒰 (fun n => (p n).1) q.1)
    (h' : Tendsto (fun n => (p n).2) 𝒰 (𝓝 q.2)) {p' : ι → X'.Sp 0} (hp' : ∀ n, p' n ∈ X'.O) {q' : X'.Sp 0} (hq' : q' ∈ X'.O) (hl : Tendsto p' 𝒰 (𝓝 q'))
    (hi : ∃ᶠ n in 𝒰, Nonempty (Building.Iso (glued (p n) (hp n)) (glued (p' n) (hp' n)))) : ∃ hO : X.retr q ∈ X.O, Nonempty (Building.Iso (glued (X.retr q) hO) (glued q' hq')) := by
  obtain ⟨h1, h2, h3, h4⟩ := retr_eq_tau hp hq h
  refine ⟨h1, ?_⟩
  have h5 : X.𝓕.famPar (X.retr q) = X.𝓕.famPar q := funext fun c => Prod.ext (funext fun e => by
    change glPar (X.retr q).1 _ = glPar q.1 _
    rw [h3]; exact glPar_tau X.hβ _) (by rw [h3]; rfl)
  have S := glueSeq_of_weak hp h1 h5 (mem_glueDom_of_tauDom h2) h h' (h4 _)
  have hb : (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (X.retr q)) (tau X.hβ X.𝓕.𝔅 X.L X.hB q.1)).IsBuilding 3 (δ.δ 0).δ := by
    have h6 := isBuilding h1
    have h7 : (X.retr q).1 = tau X.hβ X.𝓕.𝔅 X.L X.hB q.1 := congrArg Prod.fst h3
    rwa [h7] at h6
  obtain ⟨hb', ⟨Φ⟩⟩ := glueBuilding_tau h2 (X.𝓕.agrees_parO (X.retr q)) (h4 _) hb
  obtain ⟨F, hF⟩ := exists_iso_of_frequently X.hβ X'.hβ (l := (𝒰 : Filter ι)) (fun 𝒱 h𝒱 => (Ultrafilter.coe_le_coe.1 h𝒱) ▸ S) (fun 𝒱 h𝒱 => (Ultrafilter.coe_le_coe.1 h𝒱) ▸ glueSeq_of_tendsto hp' hq' hl) hb' (isBuilding hq')
    (hi.mono fun n ⟨Ψ⟩ => ⟨isBuilding (hp n), isBuilding (hp' n), Ψ.φ, Ψ.rel⟩)
  have Ψ : Building.Iso (⟨_, _, hb'⟩ : Building H 3 (δ.δ 0).δ) (glued q' hq') := Building.Iso.ofRel (α := ⟨_, _, hb'⟩) (β := glued q' hq') F hF
  have key : ∀ y : (GSp δ X.hB X.N) 0, ∀ e : y = tau X.hβ X.𝓕.𝔅 X.L X.hB q.1, ∀ hy : (glueBuilding X.β X.𝓕.𝔅 X.L (X.𝓕.agrees_parO (X.retr q)) y).IsBuilding 3 (δ.δ 0).δ,
      Nonempty (Building.Iso (⟨_, _, hy⟩ : Building H 3 (δ.δ 0).δ) (glued q' hq')) := by
    rintro _ rfl _
    exact ⟨Φ.symm.trans Ψ⟩
  exact key _ (congrArg Prod.fst h3) (isBuilding h1)

/-- **13.2: the closure of the image of a neighbourhood in a chart lies in the image of the chart.** Every `p₀ ∈ O` has an open neighbourhood `V` such that for every chart `Ψ'`, points `p_n ∈ O`, and points
`p'_n → p'` of `O'`, the following holds: if `p_n ∈ V` and `Ψ(p_n) ≅ Ψ'(p'_n)` for infinitely many `n`, then `Ψ(p) ≅ Ψ'(p')` for a point `p ∈ O`. -/
theorem exists_closed_nhds [CompactSpace Q] {p₀ : X.Sp 0} (hp₀ : p₀ ∈ X.O) : ∃ V : Set (X.Sp 0), IsOpen V ∧ p₀ ∈ V ∧ ∀ (X' : ChartData δ) (p : ℕ → X.Sp 0) (hp : ∀ n, p n ∈ X.O) (p' : ℕ → X'.Sp 0)
    (hp' : ∀ n, p' n ∈ X'.O) (q' : X'.Sp 0) (hq' : q' ∈ X'.O), Tendsto p' atTop (𝓝 q') → (∃ᶠ n in atTop, p n ∈ V ∧ Nonempty (Building.Iso (glued (p n) (hp n)) (glued (p' n) (hp' n)))) →
      ∃ (q : X.Sp 0) (hq : q ∈ X.O), Nonempty (Building.Iso (glued q hq) (glued q' hq')) := by
  obtain ⟨-, W, hW, h1⟩ := X.retr.relOpen
  have h2 : p₀ ∈ W := (h1 ▸ X.retr.retract_subset hp₀ : p₀ ∈ W ∩ _).1
  obtain ⟨ε, hε, h3⟩ := Metric.isOpen_iff.1 hW p₀ h2
  refine ⟨ball p₀ (ε / 2), isOpen_ball, mem_ball_self (half_pos hε), fun X' p hp p' hp' q' hq' hl hi => ?_⟩
  -- an ultrafilter which contains the set of the given `n`, and a sequence in the ball
  set G : Set ℕ := {n | p n ∈ ball p₀ (ε / 2) ∧ Nonempty (Building.Iso (glued (p n) (hp n)) (glued (p' n) (hp' n)))} with hG
  have hne : (atTop ⊓ 𝓟 G).NeBot := frequently_mem_iff_neBot.1 hi
  obtain ⟨𝒰, h4⟩ := Ultrafilter.exists_le (atTop ⊓ 𝓟 G)
  obtain ⟨h5, h6⟩ := le_inf_iff.1 h4
  rw [le_principal_iff] at h6
  classical
  set s : ℕ → X.Sp 0 := fun n => if n ∈ G then p n else p₀ with hs
  have hs1 : ∀ n, s n ∈ X.O := fun n => by by_cases h : n ∈ G <;> simp only [hs, if_pos, if_neg, h, not_false_iff] <;> [exact hp n; exact hp₀]
  have hs2 : ∀ n, ‖s n - p₀‖ ≤ ε / 2 := fun n => by
    by_cases h : n ∈ G
    · simp only [hs, if_pos h]; exact (mem_ball_iff_norm.1 h.1).le
    · simp only [hs, if_neg h]; rw [sub_self, norm_zero]; exact (half_pos hε).le
  obtain ⟨q, h7, h8, h9⟩ := exists_weak_limit 𝒰 s p₀ hs2
  have h10 : q ∈ X.retr.U := by
    rw [h1]
    refine ⟨h3 (mem_ball_iff_norm.2 (h7.trans_lt (half_lt_self hε))), fun m => ?_⟩
    exact ge_of_tendsto (((continuous_apply m).tendsto _).comp h8.r) (Eventually.of_forall fun n => r_nonneg (hs1 n) m)
  obtain ⟨h11, h12⟩ := exists_iso_of_weak hs1 h10 h8 h9 hp' hq' (hl.mono_left h5) (Eventually.frequently (by
    filter_upwards [h6] with n hn
    have e : p n = s n := by simp only [hs, if_pos hn]
    obtain ⟨Φ⟩ := hn.2
    have key : ∀ y, y = p n → ∀ hy : y ∈ X.O, Nonempty (Building.Iso (glued y hy) (glued (p' n) (hp' n))) := by rintro _ rfl _; exact ⟨Φ⟩
    exact key _ e.symm _))
  exact ⟨_, h11, h12⟩

end ChartData

/-! ## 4. The uniformizers -/

/-- **13.2 for the uniformizers of the category of the stable buildings**: `cl [Ψ(V)] ⊂ [Ψ(O)]` for a neighbourhood `V` of every point of `O`. This is the field `imageClosed` of
`GWMemoir.General.PolyfoldData`. -/
theorem imageClosed_buildingUniformizers [T2Space Q] [CompactSpace Q] {𝒞 : ChartData δ → Prop} : ImageClosed (buildingUniformizers δ 𝒞) := by
  rintro ⟨_, a, -, X, hX, -, rfl⟩ o
  obtain ⟨V, hV, h1, h2⟩ := ChartData.exists_closed_nhds (X := X) o.down.2
  refine ⟨{x : X.Space | x.down.1 ∈ V}, hV.preimage (continuous_subtype_val.comp continuous_uliftDown), h1, ?_⟩
  have key : ∀ (X' : ChartData δ) (hX' : X'.IsFull) (Ψ' : (buildings δ).Uniformizer), Ψ' = X'.uniformizer hX' → ∀ (q : ℕ → X.Space) (q' : ℕ → Ψ'.O) (p' : Ψ'.O), (∀ k, (q k).down.1 ∈ V) →
      Tendsto q' atTop (𝓝 p') → (∀ k, (buildings δ).π (ChartData.obj (q k)) = (buildings δ).π (Ψ'.obj (q' k))) → ∃ p : X.Space, (buildings δ).π (ChartData.obj p) = (buildings δ).π (Ψ'.obj p') := by
    rintro X' hX' _ rfl q (q' : ℕ → X'.Space) (p' : X'.Space) h3 h4 h5
    have h6 : Tendsto (fun k => (q' k).down.1) atTop (𝓝 p'.down.1) := ((continuous_subtype_val.comp continuous_uliftDown).tendsto p').comp h4
    obtain ⟨p, hp, hi⟩ := h2 X' (fun k => (q k).down.1) (fun k => (q k).down.2) (fun k => (q' k).down.1) (fun k => (q' k).down.2) p'.down.1 p'.down.2 h6
      (Eventually.of_forall fun k => ⟨h3 k, (namedBuildings_π_eq_iff _ _ _ _ _).1 (h5 k)⟩).frequently
    exact ⟨ULift.up ⟨p, hp⟩, (namedBuildings_π_eq_iff _ _ _ _ _).2 hi⟩
  intro Ψ'
  obtain ⟨X', hX', -, e⟩ := Ψ'.2.choose_spec.2
  exact key X' hX' Ψ'.1 e

/-- **An example over the ellipsoid**: a chart at a building of height two, a neighbourhood `V` of the centre as in `ChartData.exists_closed_nhds`, and a sequence `p_n ∈ V ∩ O` with `Ψ(p_n)` of height one which
converges to the centre. -/
theorem exists_closed_nhds_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (X : ChartData δ) (V : Set (X.Sp 0)) (p : ℕ → X.Sp 0) (hp : ∀ n, p n ∈ X.O), X.B.top = 1 ∧ IsOpen V ∧ X.center ∈ V ∧ (∀ n, p n ∈ V) ∧
      (∀ n, (ChartData.glued (p n) (hp n)).data.top = 0) ∧ Tendsto p atTop (𝓝 X.center) ∧ ImageClosed (buildingUniformizers δ fun _ => True) ∧ Nonempty (buildingUniformizers δ fun _ => True).Unif := by
  obtain ⟨δ, X, h1, h2, -⟩ := exists_full_chartData_ellipsoid hb hirr
  obtain ⟨V, hV, h3, -⟩ := ChartData.exists_closed_nhds X.center_mem
  have h4 : ∀ n : ℕ, ∃ p, p ∈ X.O ∧ p ∈ V ∩ ball X.center (1 / ((n : ℝ) + 1)) ∧ ∀ m, 0 < p.1.1 m := fun n =>
    X.exists_pos_mem (inter_mem (hV.mem_nhds h3) (ball_mem_nhds _ (by positivity)))
  choose p hp hp' hr using h4
  refine ⟨δ, X, V, p, hp, h1, hV, h3, fun n => (hp' n).1, fun n => ?_, ?_, imageClosed_buildingUniformizers, ⟨⟨_, _, ChartData.uniformizer_isAt h2 X.centerPt, X, h2, trivial, rfl⟩⟩⟩
  · refine (floorIndex_last (n := X.B.top) (r := (p n).1.1)).trans ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun m _ => (hr n m).ne'
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hp' n).2).le) tendsto_one_div_add_atTop_nhds_zero_nat)

end SFT
