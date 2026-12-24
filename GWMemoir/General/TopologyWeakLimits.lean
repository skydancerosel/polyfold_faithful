import GWMemoir.General.GoodFamilyLimits
import GWMemoir.P1Prop23

/-!
# Weak limits of the sections of a good uniformizing family

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3, the proof of Theorem 3.22:
the neighbourhood `U(q₀) = (V ⊕ U₀) ∩ K` and the sequences in it.

A bounded sequence in `E_u ⊂ H^{3,δ₀}_c(S, u^*TQ)` has a weak limit along an ultrafilter, since the norm is
that of a closed subspace of a product of Hilbert spaces.  The inclusion `H^{3,δ₀} → H²` of the blocks is compact
(`δ₀ > 0`), hence the sections converge uniformly to the weak limit.

* `HolAtlas.weakSize`: the sum of the norms of the blocks in `H²`; `HolAtlas.read_le_weakSize`: it bounds the
  values of the section.
* `HolAtlas.tendsto_weakSize`: it tends to `0` for a bounded sequence with weak limit `0`.
* **`GoodData.exists_weak_limit`**: a bounded sequence in `E_u` has a limit `w` along an ultrafilter, in the closed ball,
  with `η_n(p_n) → η(p)` for `p_n → p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ}

namespace HolAtlas

variable {X : NodalSurface m} {u : X.S → Q} {A : HolAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-! ## 1. The sup bound by the norm of `H²` -/

/-- The sum of the norms of the blocks in `H²`. -/
def weakSize (v : (A.blocks δ h0 hmono) 0) : ℝ :=
  ∑ i, ∑ k, ‖p1pqI δ h0 hmono (discBlock v i k)‖ +
    ∑ x, ∑ k, (|(neckBlock v x k).1| + ‖p1pqI δ h0 hmono (neckBlock v x k).2‖)

lemma disc_le_weakSize (v : (A.blocks δ h0 hmono) 0) (i : A.ι) (k : Fin (finrank ℝ E)) :
    ‖p1pqI δ h0 hmono (discBlock v i k)‖ ≤ weakSize v := by
  have h1 : ‖p1pqI δ h0 hmono (discBlock v i k)‖ ≤ ∑ k, ‖p1pqI δ h0 hmono (discBlock v i k)‖ :=
    Finset.single_le_sum (f := fun k => ‖p1pqI δ h0 hmono (discBlock v i k)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
  have h2 : ∑ k, ‖p1pqI δ h0 hmono (discBlock v i k)‖ ≤
      ∑ i, ∑ k, ‖p1pqI δ h0 hmono (discBlock v i k)‖ :=
    Finset.single_le_sum (f := fun i => ∑ k, ‖p1pqI δ h0 hmono (discBlock v i k)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ x, ∑ k, (|(neckBlock v x k).1| + ‖p1pqI δ h0 hmono (neckBlock v x k).2‖) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [weakSize]
  linarith

lemma neck_le_weakSize (v : (A.blocks δ h0 hmono) 0) (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    |(neckBlock v x k).1| + ‖p1pqI δ h0 hmono (neckBlock v x k).2‖ ≤ weakSize v := by
  have h1 : |(neckBlock v x k).1| + ‖p1pqI δ h0 hmono (neckBlock v x k).2‖ ≤
      ∑ k, (|(neckBlock v x k).1| + ‖p1pqI δ h0 hmono (neckBlock v x k).2‖) :=
    Finset.single_le_sum
      (f := fun k => |(neckBlock v x k).1| + ‖p1pqI δ h0 hmono (neckBlock v x k).2‖)
      (fun _ _ => by positivity) (Finset.mem_univ k)
  have h2 : ∑ k, (|(neckBlock v x k).1| + ‖p1pqI δ h0 hmono (neckBlock v x k).2‖) ≤
      ∑ x, ∑ k, (|(neckBlock v x k).1| + ‖p1pqI δ h0 hmono (neckBlock v x k).2‖) :=
    Finset.single_le_sum
      (f := fun x => ∑ k, (|(neckBlock v x k).1| + ‖p1pqI δ h0 hmono (neckBlock v x k).2‖))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ x)
  have h3 : 0 ≤ ∑ i, ∑ k, ‖p1pqI δ h0 hmono (discBlock v i k)‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [weakSize]
  linarith

lemma weakSize_nonneg (v : (A.blocks δ h0 hmono) 0) : 0 ≤ weakSize v :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)

/-- **The values of a section are bounded by the norms of the blocks in `H²`.** -/
theorem read_le_weakSize (hu : Continuous u) : ∃ C > 0, ∀ {η : Section E X}
    {v : (A.blocks δ h0 hmono) 0}, IsContSection u η → IsRep η v →
      (∀ i, ∀ y ∈ A.discCore i, ‖rd (A.discQ i) (u y) (η y)‖ ≤ C * weakSize v) ∧
      ∀ x, ∀ y ∈ A.neckCore x, ‖rd (A.neckQ x) (u y) (η y)‖ ≤ C * weakSize v := by
  set c := ∑ k, ‖Module.finBasis ℝ E k‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨3 * c + 1, by positivity, fun {η v} h1 h2 => ?_⟩
  have hw := weakSize_nonneg v
  have key : ∀ w : E, (∀ k, |crd k w| ≤ 3 * weakSize v) → ‖w‖ ≤ (3 * c + 1) * weakSize v :=
    fun w hw' => by
      have h3 := norm_le_of_crd_le hw'
      have h4 : 3 * weakSize v * c = 3 * c * weakSize v := by ring
      rw [h4] at h3
      nlinarith
  refine ⟨fun i y hy => key _ fun k => ?_, fun x y hy => key _ fun k => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    have hys := (A.disc i).map_target (closedBall_one_sub i hz)
    have hp : (discStrip (A.disc i ((A.disc i).symm z))).1 ^ 2 +
        ((discStrip (A.disc i ((A.disc i).symm z))).2 - 1 / 2) ^ 2 ≤ 1 / 16 := by
      rw [(A.disc i).right_inv (closedBall_one_sub i hz)]
      exact discStrip_core (mem_closedBall_zero_iff.1 hz)
    have h3 := abs_le_of_ae_eq (p1pqI δ h0 hmono (discBlock v i k)) isOpen_discD discD_sub
      (continuousOn_discRep hu h1 i k) (h2.1 i k) _ (mem_discD_of_core hp)
    rw [discRep_apply, discCut_eq_one hp, one_mul, A.eq_discPt hys] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (disc_le_weakSize v i k) (by norm_num))
  · have hys := A.neckCore_sub x hy
    obtain ⟨z, hz, rfl⟩ := hy
    set y := (A.neck x).symm z
    have hzy : A.neck x y = z := (A.neck x).right_inv (closedBall_exp_sub x hz)
    have hn := neck_le_weakSize v x k
    have hn1 := abs_nonneg (neckBlock v x k).1
    have hn2 := norm_nonneg (p1pqI δ h0 hmono (neckBlock v x k).2)
    by_cases hyx : y = x.1
    · rw [hyx]
      have h4 : |crd k (rd (A.neckQ x) (u x.1) (η x.1))| = |(neckBlock v x k).1| :=
        (congrArg abs (h2.2 x k).1).symm
      rw [h4]
      linarith
    · obtain ⟨p, hp, hp1, -⟩ := A.eq_neckPt hys hyx
      have hp2 : 1 ≤ p.1 := le_of_norm_expPolar_le (T := 1) (by
        rw [hp1, hzy]; simpa using mem_closedBall_zero_iff.1 hz)
      have h3 := p1pq_abs_le_half (p1pqI δ h0 hmono (neckBlock v x k).2) (a := 0)
        (continuousOn_neckRep hu h1 x k) (neckRep_add_one x k η) (h2.2 x k).2 (p := p)
        (by linarith)
      rw [neckRep_apply, Real.smoothTransition.one_of_one_le hp2, one_mul, ← (h2.2 x k).1, hp]
        at h3
      have h4 := abs_sub_abs_le_abs_sub (crd k (rd (A.neckQ x) (u y) (η y))) (neckBlock v x k).1
      linarith

/-! ## 2. Weak convergence -/

variable {l : Ultrafilter ℕ}

/-- **Bounded sequences in the space of the blocks have weak limits.** -/
theorem weakLimits_blocks : P1pqWL l ((A.blocks δ h0 hmono) 0) :=
  p1pq_WL_prod
    (p1pq_WL_pi fun _ => p1pq_WL_H 3 (Neck.δ_nonneg δ h0 hmono 0))
    (p1pq_WL_pi fun _ => p1pq_WL_prod p1pq_WL_real (p1pq_WL_H 3 (Neck.δ_nonneg δ h0 hmono 0)))

/-- **The blocks of a weakly convergent bounded sequence converge in `H²`.** -/
theorem tendsto_weakSize (hδ0 : 0 < δ 0) {v : ℕ → (A.blocks δ h0 hmono) 0}
    {w : (A.blocks δ h0 hmono) 0} {R : ℝ} (hR : ∀ n, ‖v n‖ ≤ R)
    (h : ∀ f : (A.blocks δ h0 hmono) 0 →L[ℝ] ℝ, Tendsto (fun n => f (v n)) l (𝓝 (f w))) :
    Tendsto (fun n => weakSize (v n - w)) l (𝓝 0) := by
  have hI : IsCompactOperator (p1pqI δ h0 hmono) := isCompactOperator_inclH le_rfl _ hδ0
  have key : ∀ T : (A.blocks δ h0 hmono) 0 →L[ℝ] H 3 (Neck.δ_nonneg δ h0 hmono 0),
      Tendsto (fun n => ‖p1pqI δ h0 hmono (T (v n - w))‖) l (𝓝 0) := fun T => by
    have h1 := p1pq_compact_strong (T := (p1pqI δ h0 hmono).comp T) (hI.comp_clm T) hR h
    have h2 := (h1.sub_const (((p1pqI δ h0 hmono).comp T) w)).norm
    rw [sub_self, norm_zero] at h2
    refine h2.congr fun n => ?_
    rw [← map_sub]; rfl
  let pd : ∀ i k, (A.blocks δ h0 hmono) 0 →L[ℝ] H 3 (Neck.δ_nonneg δ h0 hmono 0) := fun i k =>
    LinearMap.mkContinuous
      { toFun := fun v => discBlock v i k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun v => by
      rw [one_mul]; exact (norm_le_pi_norm (v.1) (i, k)).trans (norm_fst_le v)
  let pn : ∀ x k, (A.blocks δ h0 hmono) 0 →L[ℝ] ℝ × H 3 (Neck.δ_nonneg δ h0 hmono 0) :=
    fun x k => LinearMap.mkContinuous
      { toFun := fun v => neckBlock v x k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun v => by
      rw [one_mul]; exact (norm_le_pi_norm (v.2) (x, k)).trans (norm_snd_le v)
  have h1 : Tendsto (fun n => ∑ i, ∑ k, ‖p1pqI δ h0 hmono (discBlock (v n - w) i k)‖) l
      (𝓝 (∑ _i : A.ι, ∑ _k : Fin (finrank ℝ E), 0)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => key (pd i k)
  have h2 : Tendsto (fun n => ∑ x, ∑ k, (|(neckBlock (v n - w) x k).1| +
      ‖p1pqI δ h0 hmono (neckBlock (v n - w) x k).2‖)) l
      (𝓝 (∑ _x : nodalPts X, ∑ _k : Fin (finrank ℝ E), (0 + 0))) := by
    refine tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun k _ => Tendsto.add ?_
      (key ((ContinuousLinearMap.snd ℝ _ _).comp (pn x k)))
    have h3 := h ((ContinuousLinearMap.fst ℝ _ _).comp (pn x k))
    have h4 := (h3.sub_const (((ContinuousLinearMap.fst ℝ _ _).comp (pn x k)) w)).abs
    rw [sub_self, abs_zero] at h4
    exact h4
  have h3 := h1.add h2
  simp only [Finset.sum_const_zero, add_zero] at h3
  exact h3

end HolAtlas

/-! ## 3. Weak limits in `E_u` -/

namespace GoodData

variable {om : SymplecticForm E Q} {δ : ℕ → ℝ} {α : StableMap om m 3 (δ 0)} {D : GoodData α}
  {l : Ultrafilter ℕ}

/-- The inclusion of `E_u` into the space of the blocks. -/
def blocksOf : D.Eu 0 →L[ℝ] (D.A.blocks δ D.centre.pos.le D.centre.mono) 0 :=
  Submodule.subtypeL ((D.A.blocks δ D.centre.pos.le D.centre.mono).levelSub
    (D.A.constraintSpace δ D.centre.pos.le D.centre.mono D.constr) 0)

lemma blocksOf_apply (w : D.Eu 0) : blocksOf w = w.1 := rfl

/-- **Bounded sequences in `E_u` have weak limits.** -/
theorem weakLimits_Eu : P1pqWL l (D.Eu 0) :=
  p1pq_WL_sub HolAtlas.weakLimits_blocks _ ((D.A.blocks δ D.centre.pos.le
    D.centre.mono).isClosed_levelSub (D.A.isClosed_constraintSpace δ D.centre.pos.le D.centre.mono
      D.constr) 0)

/-- **A weakly convergent bounded sequence converges uniformly**: `η_n(p_n) → η(p)` for `p_n → p`. -/
theorem tendsto_vecAt_of_weak {w : D.Eu 0} {ww : ℕ → D.Eu 0} {R : ℝ} (hR : ∀ n, ‖ww n‖ ≤ R)
    (hw : ∀ f : D.Eu 0 →L[ℝ] ℝ, Tendsto (fun n => f (ww n)) l (𝓝 (f w))) {κ : Type}
    {𝒱 : Ultrafilter κ} {N : κ → ℕ} (hN : Tendsto N 𝒱 l) {p : α.dom.S} {pp : κ → α.dom.S}
    (hp : Tendsto pp 𝒱 (𝓝 p)) :
    Tendsto (fun k => vecAt α.u (D.sec (ww (N k))) (pp k)) 𝒱 (𝓝 (vecAt α.u (D.sec w) p)) := by
  have hu := α.continuous
  have hs : Tendsto (fun k => HolAtlas.weakSize (blocksOf (ww (N k) - w))) 𝒱 (𝓝 0) := by
    have h1 := HolAtlas.tendsto_weakSize (l := l) D.centre.pos (v := fun n => blocksOf (ww n))
      (w := blocksOf w) (R := R) (fun n => hR n) fun f => hw (f.comp blocksOf)
    refine (h1.comp hN).congr fun k => ?_
    rw [map_sub]; rfl
  -- it suffices to have a chart in which the readings converge uniformly
  have key : ∀ (ψ : OpenPartialHomeomorph Q E), ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
      ∀ K : Set α.dom.S, IsClosed K → (∀ y ∈ K, α.u y ∈ ψ.source) → (∀ᶠ n in 𝒱, pp n ∈ K) →
      (∃ C, ∀ v : D.Eu 0, ∀ y ∈ K,
        ‖HolAtlas.rd ψ (α.u y) (D.sec v y)‖ ≤ C * HolAtlas.weakSize (blocksOf v)) →
      Tendsto (fun k => vecAt α.u (D.sec (ww (N k))) (pp k)) 𝒱 (𝓝 (vecAt α.u (D.sec w) p)) := by
    rintro ψ hψ K hK hKψ hpK ⟨C, hC⟩
    have hps : α.u p ∈ ψ.source := hKψ _ (hK.mem_of_tendsto hp hpK)
    have h1 : Tendsto (fun n => HolAtlas.rd ψ (α.u (pp n)) (D.sec w (pp n))) 𝒱
        (𝓝 (HolAtlas.rd ψ (α.u p) (D.sec w p))) :=
      ((D.isContSection_sec w).continuousAt_rd hu hψ hps).tendsto.comp hp
    have h2 : Tendsto (fun n => HolAtlas.rd ψ (α.u (pp n)) (D.sec (ww (N n) - w) (pp n))) 𝒱
        (𝓝 0) := by
      refine squeeze_zero_norm' (hpK.mono fun n hn => hC (ww (N n) - w) _ hn) ?_
      simpa using hs.const_mul C
    have h4 : Tendsto (fun n => HolAtlas.rd ψ (α.u (pp n)) (D.sec (ww (N n)) (pp n))) 𝒱
        (𝓝 (HolAtlas.rd ψ (α.u p) (D.sec w p))) := by
      have h5 := h2.add h1
      rw [zero_add] at h5
      refine h5.congr fun n => ?_
      rw [← map_add]
      congr 1
      have e : D.sec (ww (N n) - w) = D.sec (ww (N n)) - D.sec w := by
        rw [sec, sec, sec, map_sub, map_sub]
      rw [e]
      exact sub_add_cancel _ _
    have h6 := (tangentChart ψ hψ).continuousAt_symm
      (x := (ψ (α.u p), HolAtlas.rd ψ (α.u p) (D.sec w p))) ⟨ψ.map_source hps, mem_univ _⟩
    have h7 : Tendsto (fun n => ψ (α.u (pp n))) 𝒱 (𝓝 (ψ (α.u p))) :=
      ((ψ.continuousAt hps).comp (f := α.u) hu.continuousAt).tendsto.comp hp
    have h8 := h6.tendsto.comp (h7.prodMk_nhds h4)
    have e0 : (tangentChart ψ hψ).symm (ψ (α.u p), HolAtlas.rd ψ (α.u p) (D.sec w p)) =
        vecAt α.u (D.sec w) p := (tangentChart ψ hψ).left_inv (x := vecAt α.u (D.sec w) p) hps
    rw [e0] at h8
    refine h8.congr' (hpK.mono fun n hn => ?_)
    exact (tangentChart ψ hψ).left_inv (x := vecAt α.u (D.sec (ww (N n))) (pp n)) (hKψ _ hn)
  obtain ⟨C, hC, hb⟩ := HolAtlas.read_le_weakSize (A := D.A) (h0 := D.centre.pos.le)
    (hmono := D.centre.mono) hu
  have hfin := D.A.fin
  have hfin' := (finite_nodalPts α.dom).to_subtype
  rcases Ultrafilter.eventually_or.1 (Eventually.of_forall fun n => D.A.mem_core (pp n)) with h | h
  · obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h
    exact key _ (D.A.discQ_mem i) _ (HolAtlas.isCompact_discCore i).isClosed
      (fun y hy => D.A.disc_image i y (D.A.discCore_sub i hy)) hi
      ⟨C, fun v => (hb (D.isContSection_sec v) (D.isRep_sec v)).1 i⟩
  · obtain ⟨x, hx⟩ := Ultrafilter.eventually_exists_iff.1 h
    exact key _ (D.A.neckQ_mem x) _ (HolAtlas.isCompact_neckCore x).isClosed
      (fun y hy => D.A.neck_image x y (D.A.neckCore_sub x hy)) hx
      ⟨C, fun v => (hb (D.isContSection_sec v) (D.isRep_sec v)).2 x⟩

/-- **Weak limits in a ball**: a sequence in the closed ball about `w₀` has a weak limit in the closed ball,
and the sections converge uniformly. -/
theorem exists_weak_limit {w₀ : D.Eu 0} {ww : ℕ → D.Eu 0} {R : ℝ} (hR : ∀ n, ‖ww n - w₀‖ ≤ R) :
    ∃ w : D.Eu 0, ‖w - w₀‖ ≤ R ∧ ∀ {κ : Type} (𝒱 : Ultrafilter κ) {N : κ → ℕ}, Tendsto N 𝒱 l →
      ∀ {p : α.dom.S} {pp : κ → α.dom.S}, Tendsto pp 𝒱 (𝓝 p) →
        Tendsto (fun k => vecAt α.u (D.sec (ww (N k))) (pp k)) 𝒱 (𝓝 (vecAt α.u (D.sec w) p)) := by
  obtain ⟨x, hx⟩ := weakLimits_Eu (l := l) (D := D) (fun n => ww n - w₀) R hR
  have h1 : ∀ f : D.Eu 0 →L[ℝ] ℝ, Tendsto (fun n => f (ww n)) l (𝓝 (f (x + w₀))) := fun f => by
    rw [map_add]
    refine ((hx f).add_const (f w₀)).congr fun n => ?_
    rw [map_sub, sub_add_cancel]
  have h2 : ∀ n, ‖ww n‖ ≤ R + ‖w₀‖ := fun n => by
    have := norm_add_le (ww n - w₀) w₀
    rw [sub_add_cancel] at this
    exact this.trans (by linarith [hR n])
  refine ⟨x + w₀, by rw [add_sub_cancel_right]; exact p1pq_weak_norm hR hx, fun 𝒱 N hN p pp hp => ?_⟩
  exact tendsto_vecAt_of_weak h2 h1 hN hp

end GoodData

end GWMemoir.General
