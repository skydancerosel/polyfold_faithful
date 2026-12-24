import GWMemoir.General.SectionOperators
import GWMemoir.General.SectionExtension
import GWMemoir.SobolevCompNCk

/-!
# Composition of sections with smooth maps: continuity in the weighted Sobolev norm

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.12 and
Theorem 5.7 (pp. 107, 164–169: the composition with smooth functions on `H^{3,δ₀}`), in the form
needed for Theorem 3.8.

A section is read on a disc, or on a neck, of an atlas with a cut-off equal to `1` on the support
of the cut-off of the atlas.  Composition with a smooth function is then the operator
`(c, r) ↦ Φ(c + r) - Φ(c)` on `ℝⁿ × H^{3,δ₀}(ℝ × S¹)ⁿ`, which is continuous.

* `exists_disc_good`, `exists_neck_good`: a function of class `(k, δ)` on the surface, read on a
  disc or on a neck with an arbitrary cut-off, lies in `H^{k,δ}(ℝ × S¹)`.
* `exists_clm_of_ae`: a linear family of functions which lie in `H^{k,δ}` is a bounded operator
  into `H^{k,δ}` if its values are continuous in the parameter.
* `cutRead χ e κ x`: the reading `F ↦ χ(p) (F(e(p)) - κ F(x))`; **`exists_input`**: applied to a
  family of functions it is continuous with values in `H^{k,δ}`.
* **`exists_comp_family`**: the composition of a continuous family with a smooth function, cut off,
  is a continuous family.
* `exists_smooth_eqOn_nhds`: a function which is smooth near a compact set agrees near it with a
  function smooth everywhere.
* **`HolAtlas.continuousAt_readSec`**: `(η, y) ↦ Tψ(u(y)) η(y)` is continuous on
  `H^{3,δ₀}_c(S, u^*TQ) × S`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.SobAlg GWMemoir.SobCompN GWMemoir.SobCompNC1
open GWMemoir.SobAlg.CompC1 (mulB val_mulB)

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-! ## 1. Readings with arbitrary cut-offs -/

section Good

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {d : ℝ} {f : X.S → F}
  {A : HolAtlas (E := E) X u}

/-- **The reading on a disc**, with a cut-off supported in `r² ≤ 3/16`. -/
theorem exists_disc_good (i : A.ι) (h : ∀ y ∈ (A.disc i).source, SobInvHloc k f y)
    (ℓ : F →L[ℝ] ℝ) {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ p ∉ KP, χ p = 0) (hd : 0 ≤ d) :
    ∃ v : H k hd, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => χ p * ℓ (f (A.discPt i p)) := by
  refine gwIsoIL_good isCompact_KP KP_sub (fun p hp => by rw [hχ0 p hp, zero_mul])
    (fun p hp => ?_) hd
  simp only [KP, mem_ofPred_eq] at hp
  have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4 := by linarith
  have h1 := HolAtlas.sobInvAt_discPt hp' (h _ ((A.disc i).map_target (A.mem_disc_target' hp')))
  exact (gwIsoIR_sobInvAt_clm h1 ℓ).smul (h := χ)
    (Eventually.of_forall fun q => hχ.contDiffAt)

/-- **The reading on a neck**, with a cut-off `b(s)` equal to `1` for `s ≥ 1` and to `0` for
`s ≤ -ε`, where the coordinate disc contains `|z| ≤ e^{2πε}`. -/
theorem exists_neck_good (hA : A.IsSeparated) (x : nodalPts X)
    (h : ∀ y ∈ (A.neck x).source, PtClass k d f y) (ℓ : F →L[ℝ] ℝ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {ε : ℝ} (hb0 : ∀ s ≤ -ε, b s = 0) (hb1 : ∀ s, 1 ≤ s → b s = 1)
   
    (ht : ∀ p : ℝ × ℝ, -ε ≤ p.1 → expPolar p ∈ (A.neck x).target) (hd : 0 ≤ d) :
    ∃ v : H k hd, (H.val v : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => b p.1 * (ℓ (f (A.neckPt x p)) - ℓ (f x.1)) := by
  set R : ℝ × ℝ → ℝ := fun p => b p.1 * (ℓ (f (A.neckPt x p)) - ℓ (f x.1))
  -- the class at every point
  have hR : ∀ p, SobInvAt saGL k R p := by
    intro p
    by_cases hp : -ε ≤ p.1
    · have hs : A.neckPt x p ∈ (A.neck x).source := (A.neck x).map_target (ht p hp)
      have hy : A.neckPt x p ∉ nodalPts X := fun hy => by
        have h1 := congrArg Subtype.val (hA x ⟨_, hy⟩ hs)
        have h2 := (A.neck x).right_inv (ht p hp)
        change A.neck x (A.neckPt x p) = _ at h2
        rw [show A.neckPt x p = x.1 from h1, A.neck_zero] at h2
        exact expPolar_ne_zero p h2.symm
      have h1 : SobInvAt saGL k (fun q => f (A.neckPt x q)) p := by
        have h2 := (LocClass.iff_hol (A.neck_hol x) hs f).1 ((h _ hs).off hy)
        rw [HolAtlas.neckPt, (A.neck x).right_inv (ht p hp)] at h2
        exact gwIsoIR_sobInvAt_expPolar h2
      have h2 := (gwIsoIR_sobInvAt_clm h1 ℓ).add (sobInvAt_const saGL (-ℓ (f x.1)) p)
      refine (h2.smul (h := fun q : ℝ × ℝ => b q.1)
        (Eventually.of_forall fun q => (hb.comp contDiff_fst).contDiffAt)).congr
          (Eventually.of_forall fun q => ?_)
      simp only [R, Pi.add_apply, smul_eq_mul, sub_eq_add_neg]
    · push Not at hp
      refine (sobInvAt_const saGL (0 : ℝ) p).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
      have hq' : q.1 < -ε := hq
      simp only [R]
      rw [hb0 q.1 hq'.le, zero_mul]
  have hRp : ∀ s t (n : ℤ), R (s, t + n) = R (s, t) := fun s t n => by
    have h1 : Function.Periodic (fun t => R (s, t)) 1 := fun t => by
      simp only [R, HolAtlas.neckPt_add_one]
    have := h1.int_mul n t
    simpa only [mul_one] using this
  -- the end
  obtain ⟨s₀, -, -, h3⟩ := (h _ (A.neck_mem x)).node_read x.2 (A.neck_hol x) (A.neck_mem x)
    (A.neck_zero x)
  set S := max s₀ 1
  obtain ⟨hd', b', hb'⟩ := h3 S (le_max_left _ _) ℓ
  have hS : 1 ≤ S := le_max_right _ _
  have hcut : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - Real.smoothTransition (q.1 - S) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const))
  have hF0 : ∀ q : ℝ × ℝ, q.1 ∉ Icc (-ε) (S + 1) →
      (1 - Real.smoothTransition (q.1 - S)) • R q = 0 := fun q hq => by
    by_cases hq0 : q.1 ≤ -ε
    · simp only [R]
      rw [hb0 _ hq0, zero_mul, smul_zero]
    · have : S + 1 < q.1 := by
        by_contra hc
        exact hq ⟨(not_le.1 hq0).le, not_lt.1 hc⟩
      rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self, zero_smul]
  obtain ⟨a, ha⟩ := gwIsoIL_good_per (k := k) (a := -ε) (b := S + 1)
    (F := fun q => (1 - Real.smoothTransition (q.1 - S)) • R q)
    (fun s t n => by simp only [hRp]) hF0
    (fun z => (hR z).smul (h := fun q : ℝ × ℝ => 1 - Real.smoothTransition (q.1 - S))
      (Eventually.of_forall fun q => hcut.contDiffAt)) hd
  refine ⟨a + b', ?_⟩
  filter_upwards [val_add_ae a b', ha, hb'] with q h1 h2 h4
  rw [h1, h2]
  refine (congrArg (_ + ·) h4).trans ?_
  simp only [smul_eq_mul, R, map_sub]
  change (1 - Real.smoothTransition (q.1 - S)) * (b q.1 *
    (ℓ (f (A.neckPt x q)) - ℓ (f x.1))) + Real.smoothTransition (q.1 - S) *
    (ℓ (f (A.neckPt x q)) - ℓ (f x.1)) = b q.1 * (ℓ (f (A.neckPt x q)) - ℓ (f x.1))
  by_cases hq : q.1 ≤ S
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hq)]; ring
  · push Not at hq
    rw [hb1 _ (hS.trans hq.le)]; ring

end Good

/-! ## 2. Bounded operators from pointwise continuity -/

section ClosedGraph

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A linear family of functions in `H^{k,δ}`** with values continuous in the parameter is a
bounded operator into `H^{k,δ}`. -/
theorem exists_clm_of_ae [CompleteSpace V] (s : V →ₗ[ℝ] (ℝ × ℝ → ℝ))
    (hs : ∀ p, Continuous fun v => s v p)
    (h : ∀ v, ∃ a : H k hd, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] s v) :
    ∃ T : V →L[ℝ] H k hd, ∀ v, (H.val (T v) : ℝ × ℝ → ℝ) =ᵐ[cyl] s v := by
  choose t ht using h
  have huniq : ∀ {a b : H k hd} {f : ℝ × ℝ → ℝ}, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl] f →
      (H.val b : ℝ × ℝ → ℝ) =ᵐ[cyl] f → a = b := fun ha hb =>
    valCLM_injective (Lp.ext (ha.trans hb.symm))
  let T : V →ₗ[ℝ] H k hd :=
    { toFun := t
      map_add' := fun v w => huniq (ht _) (by
        filter_upwards [val_add_ae (t v) (t w), ht v, ht w] with p h1 h2 h3
        rw [h1, h2, h3, map_add]; rfl)
      map_smul' := fun c v => huniq (ht _) (by
        filter_upwards [val_smul_ae c (t v), ht v] with p h1 h2
        rw [RingHom.id_apply, h1, h2, map_smul]; rfl) }
  have hT : Continuous T := by
    refine LinearMap.continuous_of_seq_closed_graph T fun v x w hv hw => ?_
    have h1 : Tendsto (fun j => H.val (t (v j))) atTop (𝓝 (H.val w)) :=
      ((valCLM k hd).continuous.tendsto w).comp hw
    obtain ⟨φ, hφ, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
    refine huniq ?_ (ht x)
    filter_upwards [h2, ae_all_iff.2 fun j => ht (v j)] with p h3 h4
    refine tendsto_nhds_unique h3 ?_
    refine (((hs p).tendsto x).comp (hv.comp hφ.tendsto_atTop)).congr fun j => ?_
    exact (h4 (φ j)).symm
  exact ⟨⟨T, hT⟩, ht⟩

end ClosedGraph

/-! ## 3. Families of readings -/

section Family

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} {S : Type}

/-- The reading `F ↦ χ(p) (F(e(p)) - κ F(x))` of a function `F` on the surface. -/
def cutRead (χ : ℝ × ℝ → ℝ) (e : ℝ × ℝ → S) (κ : ℝ) (x : S) (F : S → W) (p : ℝ × ℝ) : W :=
  χ p • (F (e p) - κ • F x)

/-- **The reading of an affine family of functions** `α + β(v)` is continuous in `v`, with values in
`H^{k,δ}`. -/
theorem exists_input [CompleteSpace V] (χ : ℝ × ℝ → ℝ) (e : ℝ × ℝ → S) (κ : ℝ) (x : S)
    (K : W ≃L[ℝ] (Fin n → ℝ)) (α : S → W) (β : V →ₗ[ℝ] (S → W))
    (hβ : ∀ y, Continuous fun v => β v y)
    (h1 : ∀ j, ∃ a : H k hd, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl]
      cutRead χ e κ x (fun y => K (α y) j))
    (h2 : ∀ v j, ∃ a : H k hd, (H.val a : ℝ × ℝ → ℝ) =ᵐ[cyl]
      cutRead χ e κ x (fun y => K (β v y) j)) :
    ∃ r : V → Fin n → H k hd, Continuous r ∧ ∀ v j, (H.val (r v j) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => K (cutRead χ e κ x (fun y => α y + β v y) p) j := by
  choose a ha using h1
  have h3 : ∀ j, ∃ T : V →L[ℝ] H k hd, ∀ v, (H.val (T v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      cutRead χ e κ x (fun y => K (β v y) j) := fun j => by
    let s : V →ₗ[ℝ] (ℝ × ℝ → ℝ) :=
      { toFun := fun v => cutRead χ e κ x (fun y => K (β v y) j)
        map_add' := fun v w => funext fun p => by
          simp only [cutRead, map_add, Pi.add_apply, smul_eq_mul]; ring
        map_smul' := fun c v => funext fun p => by
          simp only [cutRead, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hc : ∀ y, Continuous fun v => K (β v y) j := fun y =>
      (continuous_apply j).comp (K.continuous.comp (hβ y))
    have hp : ∀ p, Continuous fun v => χ p * (K (β v (e p)) j - κ * K (β v x) j) := fun p =>
      continuous_const.mul ((hc (e p)).sub (continuous_const.mul (hc x)))
    exact exists_clm_of_ae s hp (h2 · j)
  choose T hT using h3
  refine ⟨fun v j => a j + T j v, continuous_pi fun j => continuous_const.add (T j).continuous,
    fun v j => ?_⟩
  filter_upwards [val_add_ae (a j) (T j v), ha j, hT j v] with p h4 h5 h6
  rw [h4, h5, h6]
  simp only [cutRead, map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
    smul_eq_mul]
  ring

/-- **The composition of a continuous family with a smooth function `Φ`**, multiplied by
`λ + q(p)`, `q ∈ H^{k,δ}`: the functions
`(λ + q(p)) (Φ(c(v) + r(v)(p)) - Φ(c(v)))` are a continuous family in `H^{k,δ}`. -/
theorem exists_comp_family (hk : 3 ≤ k) (K : W ≃L[ℝ] (Fin n → ℝ)) {Φ : W → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {v₀ : V} {c : V → W} (hc : ContinuousAt c v₀)
    {r : V → Fin n → H k hd} (hr : Continuous r) {R : V → ℝ × ℝ → W}
    (hrR : ∀ v j, (H.val (r v j) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => K (R v p) j) (lam : ℝ) (q : H k hd) :
    ∃ P : V → H k hd, ContinuousAt P v₀ ∧ ∀ v, (H.val (P v) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun p => (lam + H.val q p) * (Φ (c v + R v p) - Φ (c v)) := by
  have hG : ContDiff ℝ ∞ fun x : Fin n → ℝ => Φ (K.symm x) := hΦ.comp K.symm.contDiff
  set C : V → H k hd := fun v => sobCompN_compShift hk hd hG (K (c v)) (r v)
  have hC : ContinuousAt C v₀ :=
    ContinuousAt.comp (f := fun v => (K (c v), r v)) (sobCompNCk_shift_contDiff hk hd
      hG).continuous.continuousAt ((K.continuous.continuousAt.comp hc).prodMk hr.continuousAt)
  refine ⟨fun v => lam • C v + mulB hk hd q (C v), (hC.const_smul lam).add
    ((mulB hk hd q).continuous.continuousAt.comp hC), fun v => ?_⟩
  filter_upwards [val_add_ae (lam • C v) (mulB hk hd q (C v)), val_smul_ae lam (C v),
    val_mulB hk hd q (C v), sobCompN_val_compShift hk hd hG (K (c v)) (r v),
    ae_all_iff.2 fun j => hrR v j] with p h1 h2 h3 h4 h5
  have h6 : (K (c v) + fun m => H.val (r v m) p) = K (c v + R v p) := by
    rw [map_add]; congr 1; funext j; exact h5 j
  rw [h1, h2, h3, h4, h6, K.symm_apply_apply, K.symm_apply_apply]
  simp only [smul_eq_mul]; ring

/-- **A function smooth near a compact set** agrees near this set with a smooth function. -/
theorem exists_smooth_eqOn_nhds [FiniteDimensional ℝ W] {D K : Set W} (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D) {Φ : W → ℝ} (hΦ : ContDiffOn ℝ ∞ Φ D) :
    ∃ Φ' : W → ℝ, ContDiff ℝ ∞ Φ' ∧ ∃ N : Set W, IsOpen N ∧ K ⊆ N ∧ N ⊆ D ∧ EqOn Φ' Φ N := by
  obtain ⟨θ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, W) (n := (⊤ : ℕ∞))
    hD.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hKD)
  have hθ : ContDiff ℝ ∞ θ := contMDiff_iff_contDiff.1 θ.contMDiff
  obtain ⟨N, hN, hKN, hN1⟩ := mem_nhdsSet_iff_exists.1 h1
  refine ⟨fun w => θ w * Φ w, contDiff_iff_contDiffAt.2 fun w => ?_, N ∩ D, hN.inter hD,
    subset_inter hKN hKD, inter_subset_right, fun w hw => ?_⟩
  · by_cases hw : w ∈ D
    · exact hθ.contDiffAt.mul (hΦ.contDiffAt (hD.mem_nhds hw))
    · have h2 : ContDiffAt ℝ ∞ (fun _ : W => (0 : ℝ)) w := contDiffAt_const
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h0 w hw] with z hz
      rw [hz, zero_mul]
  · change θ w * Φ w = Φ w
    rw [show θ w = 1 from hN1 hw.1, one_mul]

end Family

/-! ## 4. Joint continuity of the values of a section -/

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hu : Continuous u)

instance : CompleteSpace (A.sectionSpace δ h0 hmono) :=
  (A.isClosed_sectionSpace δ h0 hmono).completeSpace_coe

/-- **`(η, y) ↦ Tψ(u(y)) η(y)` is continuous.** -/
theorem continuousAt_readSec {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (v₀ : A.sectionSpace δ h0 hmono) {y₀ : X.S}
    (hy₀ : u y₀ ∈ ψ.source) : ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S =>
      rd ψ (u p.2) (toSec hu p.1 p.2)) (v₀, y₀) := by
  obtain ⟨U, hU, hUs, hUc⟩ := local_compact_nhds ((ψ.open_source.preimage hu).mem_nhds hy₀)
  let ev : X.S → A.sectionSpace δ h0 hmono →L[ℝ] E := fun y =>
    ⟨{ toFun := fun v => (toSec hu v y : E)
       map_add' := fun v w => congrFun (map_add (toSec hu) v w) y
       map_smul' := fun c v => congrFun (map_smul (toSec hu) c v) y }, continuous_toSec hu y⟩
  let g : U → A.sectionSpace δ h0 hmono →L[ℝ] E := fun y => (rd ψ (u y.1)).comp (ev y.1)
  have hcy : ∀ v : A.sectionSpace δ h0 hmono, ∀ y ∈ U,
      ContinuousAt (fun y => rd ψ (u y) (toSec hu v y)) y := fun v y hy =>
    (isContSection_toSec hu v).continuousAt_rd hu hψ (hUs hy)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun v => by
    obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn (f := fun y => rd ψ (u y) (toSec hu v y))
      fun y hy => (hcy v y hy).continuousWithinAt
    exact ⟨C, fun y => hC y.1 y.2⟩
  have h1 : Tendsto (fun p : A.sectionSpace δ h0 hmono × X.S => rd ψ (u p.2) (toSec hu v₀ p.2))
      (𝓝 (v₀, y₀)) (𝓝 (rd ψ (u y₀) (toSec hu v₀ y₀))) :=
    (hcy v₀ y₀ (mem_of_mem_nhds hU)).tendsto.comp continuousAt_snd
  have h2 : Tendsto (fun p : A.sectionSpace δ h0 hmono × X.S =>
      rd ψ (u p.2) (toSec hu (p.1 - v₀) p.2)) (𝓝 (v₀, y₀)) (𝓝 0) := by
    have h3 : Tendsto (fun p : A.sectionSpace δ h0 hmono × X.S => C * ‖p.1 - v₀‖)
        (𝓝 (v₀, y₀)) (𝓝 0) := by
      have h4 : ContinuousAt (fun p : A.sectionSpace δ h0 hmono × X.S => C * ‖p.1 - v₀‖)
          (v₀, y₀) := by fun_prop
      simpa using h4.tendsto
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [continuousAt_snd.preimage_mem_nhds hU] with p hp
    exact ((g ⟨p.2, hp⟩).le_opNorm (p.1 - v₀)).trans
      (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  have h5 := h2.add h1
  rw [zero_add] at h5
  refine h5.congr fun p => ?_
  rw [map_sub]
  exact (map_add (rd ψ (u p.2)) _ _).symm.trans (congrArg _ (sub_add_cancel _ _))

end HolAtlas

end GWMemoir.General
