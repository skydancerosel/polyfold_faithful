import GWMemoir.General.SectionReading

/-!
# Completeness of the norms of `H^{3,δ₀}_c(S, u^*TQ)` and of `E_u`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1, pp. 66–68: a finite
choice of the semi-norms of p. 66 defines a complete norm on `H^{3,δ₀}_c(S, u^*TQ)`, and the
subspace `E_u` of the linear constraints is closed.  Here `S` is any nodal surface, `Q` any
manifold, `u` any continuous map and `A` any holomorphic atlas along `u`.

* `HolAtlas.continuousAt_of_disc`, `HolAtlas.continuousAt_of_neck`, `HolAtlas.continuousAt_node`:
  a section whose representatives are continuous is continuous; at a nodal point this is the decay
  of the remainder in `H^{3,δ}` for `s → ∞`.
* **`HolAtlas.exists_limit_section`**: if the representatives of continuous sections `ηₙ` converge
  in the space of the tuples, then `ηₙ` converges at every point to a continuous section with the
  limit as representatives.
* **`HolAtlas.IsRep.section_unique`**: a continuous section is determined by its representatives.
* **`HolAtlas.sectionsClosed`**, **`HolAtlas.constraintsClosed`**,
  `HolAtlas.sectionSpace_eq_sectionsSub`, `HolAtlas.constraintSpace_eq_constraintsSub`,
  `HolAtlas.mem_level_iff`: the space of the sections is closed, and level `k` consists of the
  sections with representatives in `H^{3+k,δ_k}`.
* `HolAtlas.exists_eval_bound`: the point evaluation is bounded.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

namespace HolAtlas

variable {A : HolAtlas (E := E) X u}

/-! ## 1. Continuity of a section from its representatives -/

/-- If the disc representatives of `η` are continuous on the disc, the section `η` is continuous
at its points. -/
lemma continuousAt_of_disc (hu : Continuous u) {η : Section E X} {i : A.ι}
    (hc : ∀ k, ContinuousOn (A.discRep i k η) discD) {y : X.S} (hy : y ∈ (A.disc i).source)
    (hy' : discStrip (A.disc i y) ∈ discD) :
    ContinuousAt (fun z => tangentCoordChange 𝓘(ℝ, E) (u z) (u y) (u z) (η z)) y := by
  refine continuousAt_tcc_of_rd hu (A.discQ_mem i) (A.disc_image i y hy) ?_
  set p₀ := discStrip (A.disc i y)
  have hK : ContinuousAt (fun p => rd (A.discQ i) (u (A.discPt i p)) (η (A.discPt i p))) p₀ := by
    refine continuousAt_of_crd fun k => ?_
    refine (((hc k).continuousAt (isOpen_discD.mem_nhds hy')).div continuous_discCut.continuousAt
      (discCut_pos hy').ne').congr ?_
    filter_upwards [isOpen_discD.mem_nhds hy'] with p hp
    rw [Pi.div_apply, discRep_apply, mul_div_cancel_left₀ _ (discCut_pos hp).ne']
  have hψ : ContinuousAt (fun z => discStrip (A.disc i z)) y :=
    contDiff_discStrip.continuous.continuousAt.comp ((A.disc i).continuousAt hy)
  refine (ContinuousAt.comp (f := fun z => discStrip (A.disc i z)) (x := y) hK hψ).congr ?_
  filter_upwards [(A.disc i).open_source.mem_nhds hy] with z hz
  simp only [comp_apply, A.eq_discPt hz]

/-- If the neck representatives of `η` are continuous on `s > 0`, the section `η` is continuous at
the points `σ(s, t)`, `s > 0`. -/
lemma continuousAt_of_neck (hu : Continuous u) {η : Section E X} {x : nodalPts X}
    (hc : ∀ k, ContinuousOn (A.neckRep x k η) (Ioi 0 ×ˢ univ)) {p₀ : ℝ × ℝ} (hp₀ : 0 < p₀.1) :
    ContinuousAt (fun z => tangentCoordChange 𝓘(ℝ, E) (u z) (u (A.neckPt x p₀)) (u z) (η z))
      (A.neckPt x p₀) := by
  have hy := A.neckPt_mem (x := x) hp₀.le
  refine continuousAt_tcc_of_rd hu (A.neckQ_mem x) (A.neck_image x _ hy) ?_
  set G : ℂ → E := fun ζ => rd (A.neckQ x) (u ((A.neck x).symm ζ)) (η ((A.neck x).symm ζ))
  have hW : (Ioi 0 ×ˢ univ : Set (ℝ × ℝ)) ∈ 𝓝 p₀ :=
    (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp₀, mem_univ _⟩
  have hK : ContinuousAt (G ∘ expPolar) p₀ := by
    refine continuousAt_of_crd fun k => ?_
    have h1 : ContinuousAt (fun p : ℝ × ℝ => Real.smoothTransition p.1) p₀ :=
      (Real.smoothTransition.continuous.comp continuous_fst).continuousAt
    refine ((((hc k).continuousAt hW).div h1 (Real.smoothTransition.pos_of_pos hp₀).ne').add
      (continuousAt_const (y := A.neckConst x k η))).congr ?_
    filter_upwards [hW] with p hp
    change A.neckRep x k η p / Real.smoothTransition p.1 + A.neckConst x k η = _
    rw [neckRep_apply, mul_div_cancel_left₀ _ (Real.smoothTransition.pos_of_pos hp.1).ne',
      sub_add_cancel]
    rfl
  have hG : ContinuousAt G (expPolar p₀) := continuousAt_of_comp_isOpenMap isOpenMap_expPolar hK
  have hr : A.neck x (A.neckPt x p₀) = expPolar p₀ :=
    (A.neck x).right_inv (A.mem_neck_target hp₀.le)
  refine (ContinuousAt.comp_of_eq hG ((A.neck x).continuousAt hy) hr).congr ?_
  filter_upwards [(A.neck x).open_source.mem_nhds hy] with z hz
  simp only [comp_apply, G, (A.neck x).left_inv hz]

/-- If moreover the neck representatives lie in `H^{3,δ}`, the section is continuous at the nodal
point. -/
lemma continuousAt_node (hu : Continuous u) {δ : ℝ} {hδ : 0 ≤ δ} {η : Section E X}
    {x : nodalPts X} (hc : ∀ k, ContinuousOn (A.neckRep x k η) (Ioi 0 ×ˢ univ))
    (hae : ∀ k, ∃ r : H 3 hδ, (H.val r : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckRep x k η) :
    ContinuousAt (fun z => tangentCoordChange 𝓘(ℝ, E) (u z) (u x.1) (u z) (η z)) x.1 := by
  refine continuousAt_tcc_of_rd hu (A.neckQ_mem x) (A.neck_image x _ (A.neck_mem x)) ?_
  refine continuousAt_of_crd fun k => ?_
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨r, hr⟩ := hae k
  obtain ⟨R, hR⟩ := exists_abs_lt_of_ae_eq_half r (hc k) (neckRep_add_one x k η) hr hε
  set T := max R 1
  have hball : A.neck x ⁻¹' Metric.ball 0 (Real.exp (-2 * Real.pi * T)) ∈ 𝓝 x.1 :=
    ((A.neck x).continuousAt (A.neck_mem x)).preimage_mem_nhds (by
      rw [A.neck_zero x]; exact Metric.ball_mem_nhds _ (Real.exp_pos _))
  filter_upwards [hball, (A.neck x).open_source.mem_nhds (A.neck_mem x)] with z hz hzs
  by_cases hzx : z = x.1
  · rw [hzx, dist_self]; exact hε
  obtain ⟨p, hp, hp1, -⟩ := A.eq_neckPt hzs hzx
  have hT : T < p.1 := lt_of_norm_expPolar_lt (by rw [hp1]; exact mem_ball_zero_iff.1 hz)
  have hb := hR p ((le_max_left _ _).trans_lt hT)
  rw [neckRep_apply, Real.smoothTransition.one_of_one_le ((le_max_right R 1).trans hT.le),
    one_mul, hp] at hb
  rw [Real.dist_eq]; exact hb

/-! ## 2. The limit of representatives -/

section Limit

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The Sobolev bound on a disc. -/
lemma abs_discRep_le (hu : Continuous u) {η : Section E X} (hc : IsContSection u η)
    {v : (A.blocks δ h0 hmono) 0} (hr : IsRep η v) (i : A.ι) (k : Fin (finrank ℝ E)) {p : ℝ × ℝ}
    (hp : p ∈ discD) : |A.discRep i k η p| ≤ 3 * ‖discBlock v i k‖ :=
  abs_le_of_ae_eq_three _ isOpen_discD discD_sub (continuousOn_discRep hu hc i k) (hr.1 i k) p hp

/-- The Sobolev bound on a neck. -/
lemma abs_neckRep_le (hu : Continuous u) {η : Section E X} (hc : IsContSection u η)
    {v : (A.blocks δ h0 hmono) 0} (hr : IsRep η v) (x : nodalPts X) (k : Fin (finrank ℝ E))
    {p : ℝ × ℝ} (hp : 0 < p.1) : |A.neckRep x k η p| ≤ 3 * ‖(neckBlock v x k).2‖ :=
  abs_le_of_ae_eq_half _ (continuousOn_neckRep hu hc x k) (neckRep_add_one x k η) (hr.2 x k).2 hp

/-- The points of the surface: the core of a disc, a nodal point, or a point `σ(s, t)`, `s ≥ 1`. -/
lemma cover_cases (A : HolAtlas (E := E) X u) (y : X.S) :
    (∃ i, y ∈ (A.disc i).source ∧ (discStrip (A.disc i y)).1 ^ 2 +
      ((discStrip (A.disc i y)).2 - 1 / 2) ^ 2 ≤ 1 / 16) ∨ (∃ x : nodalPts X, y = x.1) ∨
      ∃ (x : nodalPts X) (p : ℝ × ℝ), 1 ≤ p.1 ∧ y = A.neckPt x p := by
  rcases A.cover y with ⟨i, hi, hn⟩ | ⟨x, hx, hn⟩
  · exact Or.inl ⟨i, hi, discStrip_core hn⟩
  · by_cases hyx : y = x.1
    · exact Or.inr (Or.inl ⟨x, hyx⟩)
    · obtain ⟨p, hp, hp1, -⟩ := A.eq_neckPt hx hyx
      exact Or.inr (Or.inr ⟨x, p, le_of_norm_expPolar_le (T := 1) (by rw [hp1]; simpa using hn),
        hp.symm⟩)

lemma discRep_sub (i : A.ι) (k : Fin (finrank ℝ E)) (η η' : Section E X) :
    A.discRep i k (η - η') = A.discRep i k η - A.discRep i k η' := by
  funext p; simp only [discRep_apply, Pi.sub_apply, map_sub, mul_sub]

lemma neckConst_sub (x : nodalPts X) (k : Fin (finrank ℝ E)) (η η' : Section E X) :
    A.neckConst x k (η - η') = A.neckConst x k η - A.neckConst x k η' := by
  simp only [neckConst_eq, Pi.sub_apply, map_sub]

lemma neckRep_sub (x : nodalPts X) (k : Fin (finrank ℝ E)) (η η' : Section E X) :
    A.neckRep x k (η - η') = A.neckRep x k η - A.neckRep x k η' := by
  funext p; simp only [neckRep_apply, neckConst_sub, Pi.sub_apply, map_sub]; ring

lemma _root_.GWMemoir.IsContSection.sub {η η' : Section E X} (h : IsContSection u η)
    (h' : IsContSection u η') : IsContSection u (η - η') := by
  have := h.add (h'.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

/-- **The limit of representatives**: if `vₙ → w` and `vₙ` represents the continuous section `ηₙ`,
then `ηₙ` converges at every point to a continuous section represented by `w`. -/
theorem exists_limit_section (hu : Continuous u) {v : ℕ → (A.blocks δ h0 hmono) 0}
    {w : (A.blocks δ h0 hmono) 0} (hv : Tendsto v atTop (𝓝 w)) {η : ℕ → Section E X}
    (hc : ∀ n, IsContSection u (η n)) (hr : ∀ n, IsRep (η n) (v n)) :
    ∃ η' : Section E X, IsContSection u η' ∧ IsRep η' w ∧
      ∀ y, Tendsto (fun n => η n y) atTop (𝓝 (η' y)) := by
  set hd := Neck.δ_nonneg δ h0 hmono 0
  have hb : ∀ i k, Tendsto (fun n => discBlock (v n) i k) atTop (𝓝 (discBlock w i k)) :=
    fun i k => (((continuous_apply (i, k)).comp continuous_fst).tendsto w).comp hv
  have hbn : ∀ x k, Tendsto (fun n => neckBlock (v n) x k) atTop (𝓝 (neckBlock w x k)) :=
    fun x k => (((continuous_apply (x, k)).comp continuous_snd).tendsto w).comp hv
  have hbc : ∀ x k, Tendsto (fun n => (neckBlock (v n) x k).1) atTop
      (𝓝 (neckBlock w x k).1) := fun x k => (continuous_fst.tendsto _).comp (hbn x k)
  have hbr : ∀ x k, Tendsto (fun n => (neckBlock (v n) x k).2) atTop
      (𝓝 (neckBlock w x k).2) := fun x k => (continuous_snd.tendsto _).comp (hbn x k)
  have hconst : ∀ n x k, (neckBlock (v n) x k).1 = A.neckConst x k (η n) :=
    fun n x k => ((hr n).2 x k).1
  -- the sup bounds
  have hF : ∀ n n' i k, ∀ p ∈ discD, |A.discRep i k (η n) p - A.discRep i k (η n') p| ≤
      3 * ‖discBlock (v n) i k - discBlock (v n') i k‖ := by
    intro n n' i k p hp
    have := abs_discRep_le hu ((hc n).sub (hc n')) ((hr n).sub (hr n')) i k hp
    rwa [discRep_sub] at this
  have hFn : ∀ n n' x k, ∀ p ∈ (Ioi (0 : ℝ) ×ˢ univ : Set (ℝ × ℝ)),
      |A.neckRep x k (η n) p - A.neckRep x k (η n') p| ≤
        3 * ‖(neckBlock (v n) x k).2 - (neckBlock (v n') x k).2‖ := by
    intro n n' x k p hp
    have := abs_neckRep_le hu ((hc n).sub (hc n')) ((hr n).sub (hr n')) x k hp.1
    rwa [neckRep_sub] at this
  -- pointwise convergence of the sections
  have hconv : ∀ y, ∃ L, Tendsto (fun n => η n y) atTop (𝓝 L) := by
    intro y
    have key : ∀ ψ : OpenPartialHomeomorph Q E, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
        u y ∈ ψ.source → (∀ k, ∃ c, Tendsto (fun n => crd k (rd ψ (u y) (η n y))) atTop (𝓝 c)) →
        ∃ L, Tendsto (fun n => η n y) atTop (𝓝 L) := by
      intro ψ hψ hy hk
      choose c hc using hk
      have h1 := ((rdInv ψ (u y)).continuous.tendsto _).comp (tendsto_of_crd hc)
      exact ⟨_, h1.congr fun n => rdInv_rd hψ hy _⟩
    rcases A.cover_cases y with ⟨i, hy, hp⟩ | ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩
    · refine key _ (A.discQ_mem i) (A.disc_image i y hy) fun k => ?_
      obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_of_bound (hb i k) fun n n' => hF n n' i k _ (mem_discD_of_core hp))
      refine ⟨c, hc.congr fun n => ?_⟩
      rw [discRep_apply, discCut_eq_one hp, one_mul, A.eq_discPt hy]
    · exact key _ (A.neckQ_mem x) (A.neck_image x _ (A.neck_mem x)) fun k =>
        ⟨_, (hbc x k).congr fun n => hconst n x k⟩
    · refine key _ (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem (by linarith))) fun k => ?_
      obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_bound (hbr x k)
        fun n n' => hFn n n' x k p ⟨show (0 : ℝ) < p.1 by linarith, mem_univ _⟩)
      refine ⟨c + (neckBlock w x k).1, (hc.add (hbc x k)).congr fun n => ?_⟩
      rw [hconst, neckRep_apply, Real.smoothTransition.one_of_one_le hp, one_mul, sub_add_cancel]
  choose η' hη' using hconv
  -- the representatives converge pointwise
  have hrd : ∀ (ψ : OpenPartialHomeomorph Q E) k y, Tendsto (fun n => crd k (rd ψ (u y) (η n y)))
      atTop (𝓝 (crd k (rd ψ (u y) (η' y)))) := fun ψ k y =>
    ((continuous_crd k).tendsto _).comp (((rd ψ (u y)).continuous.tendsto _).comp (hη' y))
  have hrep : ∀ i k p, Tendsto (fun n => A.discRep i k (η n) p) atTop
      (𝓝 (A.discRep i k η' p)) := fun i k p => tendsto_const_nhds.mul (hrd _ k _)
  have hcn : ∀ x k, Tendsto (fun n => A.neckConst x k (η n)) atTop
      (𝓝 (A.neckConst x k η')) := fun x k => hrd _ k _
  have hrepn : ∀ x k p, Tendsto (fun n => A.neckRep x k (η n) p) atTop
      (𝓝 (A.neckRep x k η' p)) := fun x k p =>
    tendsto_const_nhds.mul ((hrd _ k _).sub (hcn x k))
  have hneck : ∀ x k, (H.val (neckBlock w x k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckRep x k η' :=
    fun x k => ae_eq_of_tendsto_Lp (f := fun n => valCLM 3 hd (neckBlock (v n) x k).2)
      (((valCLM 3 hd).continuous.tendsto _).comp (hbr x k)) (fun n => ((hr n).2 x k).2)
      (ae_of_all _ fun p => hrepn x k p)
  have hIsRep : IsRep η' w := by
    refine ⟨fun i k => ?_, fun x k => ⟨?_, hneck x k⟩⟩
    · exact ae_eq_of_tendsto_Lp (f := fun n => valCLM 3 hd (discBlock (v n) i k))
        (((valCLM 3 hd).continuous.tendsto _).comp (hb i k)) (fun n => (hr n).1 i k)
        (ae_of_all _ fun p => hrep i k p)
    · exact tendsto_nhds_unique (hbc x k) ((hcn x k).congr fun n => (hconst n x k).symm)
  refine ⟨η', fun y => ?_, hIsRep, hη'⟩
  -- continuity of the limit
  have hcontn : ∀ x k, ContinuousOn (A.neckRep x k η') (Ioi 0 ×ˢ univ) := fun x k =>
    (tendstoUniformlyOn_of_bound (hbr x k) (fun n n' p hp => hFn n n' x k p hp)
      (hrepn x k)).continuousOn
      (Frequently.of_forall fun n => continuousOn_neckRep hu (hc n) x k)
  rcases A.cover_cases y with ⟨i, hy, hp⟩ | ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩
  · exact continuousAt_of_disc hu (fun k =>
      (tendstoUniformlyOn_of_bound (hb i k) (fun n n' p hp => hF n n' i k p hp)
        (hrep i k)).continuousOn
        (Frequently.of_forall fun n => continuousOn_discRep hu (hc n) i k)) hy
      (mem_discD_of_core hp)
  · exact continuousAt_node hu (hcontn x) fun k => ⟨_, hneck x k⟩
  · exact continuousAt_of_neck hu (hcontn x) (by linarith)

/-- **A continuous section with vanishing representatives vanishes.** -/
theorem IsRep.eq_zero (hu : Continuous u) {η : Section E X} (hc : IsContSection u η)
    (h : IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) η 0) : η = 0 := by
  funext y
  have key : ∀ ψ : OpenPartialHomeomorph Q E, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
      u y ∈ ψ.source → (∀ k, crd k (rd ψ (u y) (η y)) = 0) → η y = 0 := by
    intro ψ hψ hy hk
    refine rd_injective hψ hy ?_
    rw [map_zero, ← crd_basis_sum (rd ψ (u y) (η y))]
    simp only [hk, zero_smul, Finset.sum_const_zero]
  have hn : ∀ x k, A.neckConst x k η = 0 := fun x k => ((h.2 x k).1).symm
  rcases A.cover_cases y with ⟨i, hy, hp⟩ | ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩
  · refine key _ (A.discQ_mem i) (A.disc_image i y hy) fun k => ?_
    have h1 := abs_discRep_le hu hc h i k (mem_discD_of_core hp)
    rw [show discBlock (0 : (A.blocks δ h0 hmono) 0) i k = 0 from rfl, norm_zero, mul_zero,
      discRep_apply, discCut_eq_one hp, one_mul, A.eq_discPt hy] at h1
    exact abs_nonpos_iff.1 h1
  · exact key _ (A.neckQ_mem x) (A.neck_image x _ (A.neck_mem x)) (hn x)
  · refine key _ (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem (by linarith))) fun k => ?_
    have h1 := abs_neckRep_le hu hc h x k (p := p) (by linarith)
    rw [show (neckBlock (0 : (A.blocks δ h0 hmono) 0) x k).2 = 0 from rfl, norm_zero, mul_zero,
      neckRep_apply, Real.smoothTransition.one_of_one_le hp, one_mul, hn, sub_zero] at h1
    exact abs_nonpos_iff.1 h1

/-- **A continuous section is determined by its representatives.** -/
theorem IsRep.section_unique (hu : Continuous u) {η η' : Section E X} (hc : IsContSection u η)
    (hc' : IsContSection u η') {v : (A.blocks δ h0 hmono) 0} (h : IsRep η v) (h' : IsRep η' v) :
    η = η' := by
  have := h.sub h'
  rw [sub_self] at this
  exact sub_eq_zero.1 (this.eq_zero hu (hc.sub hc'))

/-! ## 3. The spaces are closed -/

variable (A δ h0 hmono)

/-- **`H^{3,δ₀}_c(S, u^*TQ)` is complete** (memoir p. 66). -/
theorem sectionsClosed (hu : Continuous u) : A.SectionsClosed δ h0 hmono := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨v, hvS, hv⟩ := mem_closure_iff_seq_limit.1 hw
  have hvS' : ∀ n, ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧
      IsRep η (v n) := hvS
  choose η hc hm hr using hvS'
  obtain ⟨η', hc', hr', hlim⟩ := exists_limit_section hu hv hc hr
  exact ⟨η', hc', fun x y hxy => tendsto_nhds_unique (hlim x)
    ((hlim y).congr fun n => (hm n x y hxy).symm), hr'⟩

/-- **`E_u` is closed** (memoir p. 68). -/
theorem constraintsClosed (hu : Continuous u) (C : LinearConstraints X E) :
    IsClosed (A.constraintsSub δ h0 hmono C : Set ((A.blocks δ h0 hmono) 0)) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨v, hvS, hv⟩ := mem_closure_iff_seq_limit.1 hw
  have hvS' : ∀ n, ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧
      IsRep η (v n) ∧ ∀ l, (η (C.pt l) : E) ∈ C.H l := hvS
  choose η hc hm hr hH using hvS'
  obtain ⟨η', hc', hr', hlim⟩ := exists_limit_section hu hv hc hr
  refine ⟨η', hc', fun x y hxy => tendsto_nhds_unique (hlim x)
    ((hlim y).congr fun n => (hm n x y hxy).symm), hr', fun l => ?_⟩
  exact (C.H l).closed_of_finiteDimensional.mem_of_tendsto (hlim (C.pt l))
    (Eventually.of_forall fun n => hH n l)

/-- `H^{3,δ₀}_c(S, u^*TQ)` is the set of the representatives itself. -/
theorem sectionSpace_eq_sectionsSub (hu : Continuous u) :
    A.sectionSpace δ h0 hmono = A.sectionsSub δ h0 hmono :=
  A.sectionSpace_eq δ h0 hmono (A.sectionsClosed δ h0 hmono hu)

/-- `E_u` is the set of the representatives of the sections with the constraints. -/
theorem constraintSpace_eq_constraintsSub (hu : Continuous u) (C : LinearConstraints X E) :
    A.constraintSpace δ h0 hmono C = A.constraintsSub δ h0 hmono C :=
  IsClosed.submodule_topologicalClosure_eq (A.constraintsClosed δ h0 hmono hu C)

variable {A δ h0 hmono}

/-- A point of the space of the sections, as a section. -/
theorem mem_sectionSpace (hu : Continuous u) {v : (A.blocks δ h0 hmono) 0} :
    v ∈ A.sectionSpace δ h0 hmono ↔
      ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧ IsRep η v := by
  rw [A.sectionSpace_eq_sectionsSub δ h0 hmono hu]; rfl

theorem mem_constraintSpace (hu : Continuous u) (C : LinearConstraints X E)
    {v : (A.blocks δ h0 hmono) 0} : v ∈ A.constraintSpace δ h0 hmono C ↔
      ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧ IsRep η v ∧
        ∀ l, (η (C.pt l) : E) ∈ C.H l := by
  rw [A.constraintSpace_eq_constraintsSub δ h0 hmono hu]; rfl

/-- **Level `k`** consists of the sections with representatives in `H^{3+k,δ_k}`. -/
theorem mem_level_iff (hu : Continuous u) (k : ℕ) (v : (A.blocks δ h0 hmono) k) :
    v ∈ (A.blocks δ h0 hmono).levelSub (A.sectionSpace δ h0 hmono) k ↔
      ∃ η : Section E X, IsContSection u η ∧ IsMatchingSection X η ∧
        IsRep η ((A.blocks δ h0 hmono).toBase k v) :=
  A.mem_sectionScale_iff δ h0 hmono (A.sectionsClosed δ h0 hmono hu) k v

/-! ## 4. The point evaluation -/

/-- **The point evaluation is bounded** by the norm of the representatives. -/
theorem exists_eval_bound (hu : Continuous u) (y : X.S) : ∃ C : ℝ, ∀ {η : Section E X}
    {v : (A.blocks δ h0 hmono) 0}, IsContSection u η → IsRep η v → ‖(η y : E)‖ ≤ C * ‖v‖ := by
  have key : ∀ ψ : OpenPartialHomeomorph Q E, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q →
      u y ∈ ψ.source → (∃ c : ℝ, ∀ {η : Section E X} {v : (A.blocks δ h0 hmono) 0},
        IsContSection u η → IsRep η v → ∀ k, |crd k (rd ψ (u y) (η y))| ≤ c * ‖v‖) →
      ∃ C : ℝ, ∀ {η : Section E X} {v : (A.blocks δ h0 hmono) 0}, IsContSection u η → IsRep η v →
        ‖(η y : E)‖ ≤ C * ‖v‖ := by
    rintro ψ hψ hy ⟨c, hc⟩
    refine ⟨‖rdInv ψ (u y)‖ * ∑ k, c * ‖Module.finBasis ℝ E k‖, fun {η v} h1 h2 => ?_⟩
    have h3 : ‖rd ψ (u y) (η y)‖ ≤ (∑ k, c * ‖Module.finBasis ℝ E k‖) * ‖v‖ := by
      rw [← crd_basis_sum (rd ψ (u y) (η y)), Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc _ ≤ (c * ‖v‖) * ‖Module.finBasis ℝ E k‖ :=
            mul_le_mul_of_nonneg_right (hc h1 h2 k) (norm_nonneg _)
        _ = _ := by ring
    calc ‖(η y : E)‖ = ‖rdInv ψ (u y) (rd ψ (u y) (η y))‖ := by rw [rdInv_rd hψ hy]
      _ ≤ ‖rdInv ψ (u y)‖ * ‖rd ψ (u y) (η y)‖ := (rdInv ψ (u y)).le_opNorm _
      _ ≤ ‖rdInv ψ (u y)‖ * ((∑ k, c * ‖Module.finBasis ℝ E k‖) * ‖v‖) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = _ := by ring
  have hd : ∀ (v : (A.blocks δ h0 hmono) 0) i k, ‖discBlock v i k‖ ≤ ‖v‖ := fun v i k =>
    (norm_le_pi_norm v.1 (i, k)).trans (norm_fst_le v)
  have hn : ∀ (v : (A.blocks δ h0 hmono) 0) x k, ‖neckBlock v x k‖ ≤ ‖v‖ := fun v x k =>
    (norm_le_pi_norm v.2 (x, k)).trans (norm_snd_le v)
  have hn1 : ∀ (v : (A.blocks δ h0 hmono) 0) x k, |(neckBlock v x k).1| ≤ ‖v‖ := fun v x k =>
    (norm_fst_le _).trans (hn v x k)
  have hn2 : ∀ (v : (A.blocks δ h0 hmono) 0) x k, ‖(neckBlock v x k).2‖ ≤ ‖v‖ := fun v x k =>
    (norm_snd_le _).trans (hn v x k)
  rcases A.cover_cases y with ⟨i, hy, hp⟩ | ⟨x, rfl⟩ | ⟨x, p, hp, rfl⟩
  · refine key _ (A.discQ_mem i) (A.disc_image i y hy) ⟨3, fun {η v} h1 h2 k => ?_⟩
    have h3 := abs_discRep_le hu h1 h2 i k (mem_discD_of_core hp)
    rw [discRep_apply, discCut_eq_one hp, one_mul, A.eq_discPt hy] at h3
    exact h3.trans (by gcongr; exact hd v i k)
  · refine key _ (A.neckQ_mem x) (A.neck_image x _ (A.neck_mem x)) ⟨1, fun {η v} h1 h2 k => ?_⟩
    rw [one_mul]
    exact (congrArg abs (h2.2 x k).1).symm.le.trans (hn1 v x k)
  · refine key _ (A.neckQ_mem x) (A.neck_image x _ (A.neckPt_mem (by linarith)))
      ⟨4, fun {η v} h1 h2 k => ?_⟩
    have h3 := abs_neckRep_le hu h1 h2 x k (p := p) (by linarith)
    rw [neckRep_apply, Real.smoothTransition.one_of_one_le hp, one_mul, ← (h2.2 x k).1] at h3
    have h4 := abs_sub_abs_le_abs_sub (crd k (rd (A.neckQ x) (u (A.neckPt x p))
      (η (A.neckPt x p)))) (neckBlock v x k).1
    linarith [hn1 v x k, hn2 v x k]

end Limit

end HolAtlas

end GWMemoir.General
