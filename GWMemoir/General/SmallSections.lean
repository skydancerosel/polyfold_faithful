import GWMemoir.General.TransversalSections
import GWMemoir.General.ExponentialSection
import GWMemoir.General.SymplecticPoints
import GWMemoir.General.MapRegularity

/-!
# Small sections of class `H^{3,δ₀}_c`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (5) and (8): the
open neighbourhoods of the zero section in `H^{3,δ₀}_c(S, u^*TQ)` consisting of sections which are
`C⁰`-small on all of `S`, and `C¹`-small on given discs.

* `HolAtlas.exists_read_bound`: the values of `η`, read in the charts of the atlas, are bounded by
  the norm of `η`, uniformly on `S`.
* **`HolAtlas.eventually_vecAt_mem`**: if `O ⊂ TQ` is open and contains the zero vectors over
  `u(S)`, then `η(z) ∈ O` for all `z ∈ S` and all small `η`.
* `HolAtlas.eventually_norm_rd_lt`: the reading of `η` in a chart is small on a compact set.
* **`HolAtlas.eventually_close_on_disc`**: `ψ ∘ exp_u(η)` is `C¹`-close to `ψ ∘ u` on a disc of the
  atlas; `HolAtlas.eventually_close_on_new_disc`: on every coordinate disc without nodal points.
* `contMDiffAt_expMap`: `exp_u(η)` is of class `C¹` off the nodal points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Module MeasureTheory Metric
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- `exp_u(η)` is of class `C¹` off the nodal points. -/
theorem contMDiffAt_expMap {L : LocalAddition E Q} {η : Section E X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : MapClass (E := E) 3 δ u) (hη : SecClass 3 δ u η) (hO : InDomain L u η) {z : X.S}
    (hz : z ∉ nodalPts X) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 (expMap L u η) z := by
  have h := (mapClass_iff le_rfl hδ).1 (mapClass_expMap le_rfl hu hη hO)
  exact contMDiffAt_of_isHlocNear X le_rfl h.1 (h.2.2 z fun p hp hzp => hz ⟨p, hp, hzp⟩)

/-- **The tube lemma for vectors over a compact set**: vectors with small coordinates over `u(K)`
lie in a given open neighbourhood of the zero vectors. -/
theorem exists_forall_vec_mem {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {K : Set Q} (hK : IsCompact K)
    (hKψ : K ⊆ ψ.source) {O : Set (TangentBundle 𝓘(ℝ, E) Q)} (hO : IsOpen O)
    (h0 : ∀ q ∈ K, (⟨q, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O) :
    ∃ ε > 0, ∀ q ∈ K, ∀ e : E, ‖HolAtlas.rd ψ q e‖ < ε →
      (⟨q, e⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O := by
  set F : E × E → TangentBundle 𝓘(ℝ, E) Q := fun z => ⟨ψ.symm z.1, dchartSymm ψ z.1 z.2⟩
  have hF : ContinuousOn F (ψ.target ×ˢ univ) := (contMDiffOn_tangentSymm hψ).continuousOn
  have hW : IsOpen (ψ.target ×ˢ univ ∩ F ⁻¹' O) :=
    hF.isOpen_inter_preimage (ψ.open_target.prod isOpen_univ) hO
  have hFq : ∀ q ∈ K, ∀ e : E, F (ψ q, HolAtlas.rd ψ q e) = ⟨q, e⟩ := fun q hq e => by
    have h1 := ψ.left_inv (hKψ hq)
    have h2 : dchartSymm ψ (ψ q) (HolAtlas.rd ψ q e) = e := HolAtlas.rdInv_rd hψ (hKψ hq) e
    refine Bundle.TotalSpace.ext h1 ?_
    exact heq_of_eq h2
  have hC : IsCompact (ψ '' K) := hK.image_of_continuousOn (ψ.continuousOn.mono hKψ)
  have hev : ∀ᶠ e in 𝓝 (0 : E), ∀ a ∈ ψ '' K, (a, e) ∈ ψ.target ×ˢ univ ∩ F ⁻¹' O := by
    refine hC.eventually_forall_of_forall_eventually fun a ha => ?_
    obtain ⟨q, hq, rfl⟩ := ha
    have h1 : (ψ q, (0 : E)) ∈ ψ.target ×ˢ univ ∩ F ⁻¹' O := by
      refine ⟨⟨ψ.map_source (hKψ hq), mem_univ _⟩, ?_⟩
      have h2 := hFq q hq 0
      rw [map_zero] at h2
      rw [mem_preimage, h2]; exact h0 q hq
    have hs : ContinuousAt (fun x : E × E => (x.2, x.1)) ((0 : E), ψ q) := by fun_prop
    exact hs.preimage_mem_nhds (hW.mem_nhds h1)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun q hq e he => ?_⟩
  have := (h (y := HolAtlas.rd ψ q e) (by simpa using he) (ψ q) (mem_image_of_mem _ hq)).2
  rwa [mem_preimage, hFq q hq e] at this

/-- A `C¹` family of maps on the ball of radius `R` is `C¹`-close to its member at `0` on smaller
balls, for small parameters. -/
theorem eventually_close_of_contDiffOn {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set V} (hW : IsOpen W) (h0W : (0 : V) ∈ W)
    {R r ε : ℝ} {Φ : V × ℂ → F} (hΦ : ContDiffOn ℝ 1 Φ (W ×ˢ ball (0 : ℂ) R)) (hrR : r < R)
    (hε : 0 < ε) : ∀ᶠ v in 𝓝 (0 : V), ∀ z ∈ closedBall (0 : ℂ) r, ‖Φ (v, z) - Φ (0, z)‖ < ε ∧
      ‖fderiv ℝ (fun z => Φ (v, z)) z - fderiv ℝ (fun z => Φ (0, z)) z‖ < ε := by
  have hO : IsOpen (W ×ˢ ball (0 : ℂ) R) := hW.prod isOpen_ball
  have hdΦ : ContinuousOn (fderiv ℝ Φ) (W ×ˢ ball (0 : ℂ) R) :=
    hΦ.continuousOn_fderiv_of_isOpen hO le_rfl
  set D : V × ℂ → ℂ →L[ℝ] F := fun x => (fderiv ℝ Φ x).comp (ContinuousLinearMap.inr ℝ V ℂ)
  have hD : ContinuousOn D (W ×ˢ ball (0 : ℂ) R) := hdΦ.clm_comp continuousOn_const
  have hDf : ∀ v ∈ W, ∀ z ∈ ball (0 : ℂ) R, fderiv ℝ (fun z => Φ (v, z)) z = D (v, z) := by
    intro v hv z hz
    have h1 : HasFDerivAt Φ (fderiv ℝ Φ (v, z)) (v, z) :=
      ((hΦ.contDiffAt (hO.mem_nhds ⟨hv, hz⟩)).differentiableAt one_ne_zero).hasFDerivAt
    exact (h1.comp z (hasFDerivAt_prodMk_right v z)).fderiv
  have key : ∀ᶠ v in 𝓝 (0 : V), ∀ z ∈ closedBall (0 : ℂ) r,
      ‖Φ (v, z) - Φ (0, z)‖ < ε ∧ ‖D (v, z) - D (0, z)‖ < ε := by
    refine (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually fun z hz => ?_
    have hz' : ((0 : V), z) ∈ W ×ˢ ball (0 : ℂ) R := ⟨h0W, closedBall_subset_ball hrR hz⟩
    have hc : ContinuousAt (fun x : V × ℂ => ((0 : V), x.2)) (0, z) := by fun_prop
    have h1 := hΦ.continuousOn.continuousAt (hO.mem_nhds hz')
    have h1' := ContinuousAt.comp (g := Φ) (f := fun x : V × ℂ => ((0 : V), x.2)) (x := (0, z)) h1 hc
    have h2 := hD.continuousAt (hO.mem_nhds hz')
    have h2' := ContinuousAt.comp (g := D) (f := fun x : V × ℂ => ((0 : V), x.2)) (x := (0, z)) h2 hc
    have h4 := (h1.sub h1').norm
    have h5 := (h2.sub h2').norm
    refine (h4.eventually (gt_mem_nhds ?_)).and (h5.eventually (gt_mem_nhds ?_))
    · simpa using hε
    · simpa using hε
  filter_upwards [hW.mem_nhds h0W, key] with v hv hk z hz
  have hzR := closedBall_subset_ball hrR hz
  rw [hDf v hv z hzR, hDf 0 h0W z hzR]
  exact hk z hz

namespace HolAtlas

variable {A : HolAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The core `{|z| ≤ 1}` of the disc `i`. -/
def discCore (A : HolAtlas (E := E) X u) (i : A.ι) : Set X.S :=
  (A.disc i).symm '' closedBall 0 1

/-- The part `{|z| ≤ e^{-2π}}` of the coordinate disc at the nodal point `x`. -/
def neckCore (A : HolAtlas (E := E) X u) (x : nodalPts X) : Set X.S :=
  (A.neck x).symm '' closedBall 0 (Real.exp (-2 * Real.pi))

lemma closedBall_one_sub (i : A.ι) : closedBall (0 : ℂ) 1 ⊆ (A.disc i).target :=
  (closedBall_subset_closedBall (by norm_num)).trans (A.disc_target i)

lemma closedBall_exp_sub (x : nodalPts X) :
    closedBall (0 : ℂ) (Real.exp (-2 * Real.pi)) ⊆ (A.neck x).target :=
  (closedBall_subset_closedBall (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))).trans
    (A.neck_target x)

lemma isCompact_discCore (i : A.ι) : IsCompact (A.discCore i) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((A.disc i).continuousOn_symm.mono (closedBall_one_sub i))

lemma isCompact_neckCore (x : nodalPts X) : IsCompact (A.neckCore x) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((A.neck x).continuousOn_symm.mono (closedBall_exp_sub x))

lemma discCore_sub (i : A.ι) : A.discCore i ⊆ (A.disc i).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (A.disc i).map_target (closedBall_one_sub i hz)

lemma neckCore_sub (x : nodalPts X) : A.neckCore x ⊆ (A.neck x).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (A.neck x).map_target (closedBall_exp_sub x hz)

lemma mem_core (A : HolAtlas (E := E) X u) (y : X.S) :
    (∃ i, y ∈ A.discCore i) ∨ ∃ x, y ∈ A.neckCore x := by
  rcases A.cover y with ⟨i, hi, hn⟩ | ⟨x, hx, hn⟩
  · exact Or.inl ⟨i, A.disc i y, mem_closedBall_zero_iff.2 hn, (A.disc i).left_inv hi⟩
  · exact Or.inr ⟨x, A.neck x y, mem_closedBall_zero_iff.2 hn, (A.neck x).left_inv hx⟩

lemma norm_le_of_crd_le {w : E} {c : ℝ} (h : ∀ k, |crd k w| ≤ c) :
    ‖w‖ ≤ c * ∑ k, ‖Module.finBasis ℝ E k‖ := by
  rw [← crd_basis_sum w, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)

/-- **The uniform bound**: the readings of `η` on the cores of the blocks are bounded by the norm of
its representatives. -/
theorem exists_read_bound (hu : Continuous u) : ∃ C > 0, ∀ {η : Section E X}
    {v : (A.blocks δ h0 hmono) 0}, IsContSection u η → IsRep η v →
      (∀ i, ∀ y ∈ A.discCore i, ‖rd (A.discQ i) (u y) (η y)‖ ≤ C * ‖v‖) ∧
      ∀ x, ∀ y ∈ A.neckCore x, ‖rd (A.neckQ x) (u y) (η y)‖ ≤ C * ‖v‖ := by
  set c := ∑ k, ‖Module.finBasis ℝ E k‖
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd : ∀ (v : (A.blocks δ h0 hmono) 0) i k, ‖discBlock v i k‖ ≤ ‖v‖ := fun v i k =>
    (norm_le_pi_norm v.1 (i, k)).trans (norm_fst_le v)
  have hn : ∀ (v : (A.blocks δ h0 hmono) 0) x k, ‖neckBlock v x k‖ ≤ ‖v‖ := fun v x k =>
    (norm_le_pi_norm v.2 (x, k)).trans (norm_snd_le v)
  have hn1 : ∀ (v : (A.blocks δ h0 hmono) 0) x k, |(neckBlock v x k).1| ≤ ‖v‖ := fun v x k =>
    (norm_fst_le _).trans (hn v x k)
  have hn2 : ∀ (v : (A.blocks δ h0 hmono) 0) x k, ‖(neckBlock v x k).2‖ ≤ ‖v‖ := fun v x k =>
    (norm_snd_le _).trans (hn v x k)
  refine ⟨4 * c + 1, by positivity, fun {η v} h1 h2 => ?_⟩
  have key : ∀ w : E, (∀ k, |crd k w| ≤ 4 * ‖v‖) → ‖w‖ ≤ (4 * c + 1) * ‖v‖ := fun w hw => by
    have h3 := norm_le_of_crd_le hw
    have h4 : 4 * ‖v‖ * c = 4 * c * ‖v‖ := by ring
    rw [h4] at h3
    nlinarith [norm_nonneg v]
  refine ⟨fun i y hy => key _ fun k => ?_, fun x y hy => key _ fun k => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    have hys := (A.disc i).map_target (closedBall_one_sub i hz)
    have hp : (discStrip (A.disc i ((A.disc i).symm z))).1 ^ 2 +
        ((discStrip (A.disc i ((A.disc i).symm z))).2 - 1 / 2) ^ 2 ≤ 1 / 16 := by
      rw [(A.disc i).right_inv (closedBall_one_sub i hz)]
      exact discStrip_core (mem_closedBall_zero_iff.1 hz)
    have h3 := abs_discRep_le hu h1 h2 i k (mem_discD_of_core hp)
    rw [discRep_apply, discCut_eq_one hp, one_mul, A.eq_discPt hys] at h3
    exact h3.trans (by linarith [hd v i k, norm_nonneg v])
  · have hys := A.neckCore_sub x hy
    obtain ⟨z, hz, rfl⟩ := hy
    set y := (A.neck x).symm z
    have hzy : A.neck x y = z := (A.neck x).right_inv (closedBall_exp_sub x hz)
    by_cases hyx : y = x.1
    · rw [hyx]
      have h4 : |crd k (rd (A.neckQ x) (u x.1) (η x.1))| ≤ ‖v‖ :=
        (congrArg abs (h2.2 x k).1).symm.le.trans (hn1 v x k)
      linarith [norm_nonneg v]
    · obtain ⟨p, hp, hp1, -⟩ := A.eq_neckPt hys hyx
      have hp2 : 1 ≤ p.1 := le_of_norm_expPolar_le (T := 1) (by
        rw [hp1, hzy]; simpa using mem_closedBall_zero_iff.1 hz)
      have h3 := abs_neckRep_le hu h1 h2 x k (p := p) (by linarith)
      rw [neckRep_apply, Real.smoothTransition.one_of_one_le hp2, one_mul, ← (h2.2 x k).1, hp]
        at h3
      have h4 := abs_sub_abs_le_abs_sub (crd k (rd (A.neckQ x) (u y) (η y))) (neckBlock v x k).1
      linarith [hn1 v x k, hn2 v x k]

/-- **`C⁰`-small sections**: for small `η` all vectors `η(z)` lie in a given open neighbourhood of
the zero vectors over `u(S)`. -/
theorem eventually_vecAt_mem (hu : Continuous u) {O : Set (TangentBundle 𝓘(ℝ, E) Q)}
    (hO : IsOpen O) (h : ∀ z, (⟨u z, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O) :
    ∀ᶠ v in 𝓝 (0 : (A.blocks δ h0 hmono) 0), ∀ η : Section E X, IsContSection u η → IsRep η v →
      ∀ z, vecAt u η z ∈ O := by
  obtain ⟨C, hC, hb⟩ := exists_read_bound (A := A) (h0 := h0) (hmono := hmono) hu
  choose ε₁ hε₁ h1 using fun i => exists_forall_vec_mem (A.discQ_mem i)
    ((isCompact_discCore i).image hu)
    (image_subset_iff.2 fun y hy => A.disc_image i y (A.discCore_sub i hy)) hO
    (fun q hq => by obtain ⟨z, -, rfl⟩ := hq; exact h z)
  choose ε₂ hε₂ h2 using fun x => exists_forall_vec_mem (A.neckQ_mem x)
    ((isCompact_neckCore x).image hu)
    (image_subset_iff.2 fun y hy => A.neck_image x y (A.neckCore_sub x hy)) hO
    (fun q hq => by obtain ⟨z, -, rfl⟩ := hq; exact h z)
  have := A.fin
  have hcv : Tendsto (fun v : (A.blocks δ h0 hmono) 0 => C * ‖v‖) (𝓝 0) (𝓝 0) := by
    have : Continuous fun v : (A.blocks δ h0 hmono) 0 => C * ‖v‖ := continuous_norm.const_mul C
    simpa using this.tendsto 0
  have e1 : ∀ᶠ v in 𝓝 (0 : (A.blocks δ h0 hmono) 0), ∀ i, C * ‖v‖ < ε₁ i :=
    eventually_all.2 fun i => hcv.eventually_lt_const (hε₁ i)
  have e2 : ∀ᶠ v in 𝓝 (0 : (A.blocks δ h0 hmono) 0), ∀ x, C * ‖v‖ < ε₂ x :=
    eventually_all.2 fun i => hcv.eventually_lt_const (hε₂ i)
  filter_upwards [e1, e2] with v h3 h4 η hc hr z
  obtain ⟨h5, h6⟩ := hb hc hr
  rcases A.mem_core z with ⟨i, hi⟩ | ⟨x, hx⟩
  · exact h1 i _ (mem_image_of_mem u hi) _ ((h5 i z hi).trans_lt (h3 i))
  · exact h2 x _ (mem_image_of_mem u hx) _ ((h6 x z hx).trans_lt (h4 x))

/-- The reading of a small section in a chart `ψ` is small over a compact set. -/
theorem eventually_norm_rd_lt [T2Space Q] (hu : Continuous u) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {K : Set X.S} (hK : IsClosed K)
    (hKψ : ∀ y ∈ K, u y ∈ ψ.source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : (A.blocks δ h0 hmono) 0), ∀ η : Section E X, IsContSection u η → IsRep η v →
      ∀ y ∈ K, ‖rd ψ (u y) (η y)‖ < ε := by
  have hKc : IsClosed (u '' K) := (hK.isCompact.image hu).isClosed
  set P : TangentBundle 𝓘(ℝ, E) Q → Q := fun x => x.proj
  have hP : Continuous P := contMDiff_proj.continuous
  have hs : IsOpen (P ⁻¹' ψ.source) := ψ.open_source.preimage hP
  have hO : IsOpen (P ⁻¹' (u '' K)ᶜ ∪ (P ⁻¹' ψ.source ∩ vecCoord ψ ⁻¹' ball 0 ε)) :=
    (hKc.isOpen_compl.preimage hP).union
      ((contMDiffOn_vecCoord hψ).continuousOn.isOpen_inter_preimage hs isOpen_ball)
  refine (eventually_vecAt_mem (A := A) (h0 := h0) (hmono := hmono) hu hO fun z => ?_).mono
    fun v hv η hc hr y hy => ?_
  · by_cases hz : u z ∈ u '' K
    · refine Or.inr ⟨?_, ?_⟩
      · obtain ⟨y, hy, hyz⟩ := hz
        change u z ∈ ψ.source
        rw [← hyz]; exact hKψ y hy
      · have h1 : vecCoord ψ (⟨u z, 0⟩ : TangentBundle 𝓘(ℝ, E) Q) = 0 :=
          (vecCoord_mk ψ (u z) 0).trans (map_zero _)
        rw [mem_preimage, h1]; exact mem_ball_self hε
    · exact Or.inl hz
  · rcases hv η hc hr y with h | h
    · exact absurd (mem_image_of_mem u hy) h
    · exact mem_ball_zero_iff.1 h.2

/-! ## `C¹`-small sections on discs -/

/-- **`C¹`-closeness on a disc of the atlas**: for small `η` the map `ψ ∘ exp_u(η)` is defined and
`C¹`-close to `ψ ∘ u` on the disc of radius `r < √2`. -/
theorem eventually_close_on_disc (L : LocalAddition E Q) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (i : A.ι)
    {r R : ℝ} (hrR : r < R) (hR : R < √2)
    (hs : ∀ z ∈ closedBall (0 : ℂ) R, u ((A.disc i).symm z) ∈ ψ.source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : (A.blocks δ h0 hmono) 0), ∀ η : Section E X, IsContSection u η → IsRep η v →
      ∀ z ∈ closedBall (0 : ℂ) r, expMap L u η ((A.disc i).symm z) ∈ ψ.source ∧
        ‖ψ (expMap L u η ((A.disc i).symm z)) - ψ (u ((A.disc i).symm z))‖ < ε ∧
        ‖fderiv ℝ (fun z => ψ (expMap L u η ((A.disc i).symm z))) z -
          fderiv ℝ (fun z => ψ (u ((A.disc i).symm z))) z‖ < ε := by
  set W := exOpen (A := A) (h0 := h0) (hmono := hmono) L ψ i R
  have hW : IsOpen W := isOpen_exOpen L ψ hu i hR
  have hsub : closedBall (0 : ℂ) R ⊆ ball 0 (√2) := closedBall_subset_ball hR
  -- the zero section
  have h3 : ∀ z ∈ ball (0 : ℂ) (√2),
      A.discVec i (z, readDisc i (0 : (A.blocks δ h0 hmono) 0) z) = ⟨u ((A.disc i).symm z), 0⟩ ∧
        readEx L ψ i ((0 : (A.blocks δ h0 hmono) 0), z) = ψ (u ((A.disc i).symm z)) := by
    intro z hz'
    have h4 := readEx_eq L ψ hu.continuous i (isContSection_zero (u := u))
      (isRep_zero (A := A) (h0 := h0) (hmono := hmono)) hz'
    exact ⟨h4.1, h4.2.trans (congrArg ψ (L.ex_zero _))⟩
  have h0W : (0 : (A.blocks δ h0 hmono) 0) ∈ W := fun z hz' => by
    have h4 := (h3 z (hsub hz')).1
    refine ⟨hsub hz', ?_, ?_⟩
    · exact h4 ▸ L.zero_mem _
    · change L.ex (A.discVec i (z, readDisc i (0 : (A.blocks δ h0 hmono) 0) z)) ∈ _
      rw [h4, L.ex_zero]
      exact hs z hz'
  set Φ : (A.blocks δ h0 hmono) 0 × ℂ → E := readEx L ψ i
  have hΦ : ContDiffOn ℝ 1 Φ (W ×ˢ ball (0 : ℂ) R) := by
    have h := contDiffOn_readEx (A := A) (h0 := h0) (hmono := hmono) L ψ hu hψ i hR 0
    rw [Nat.cast_zero, zero_add] at h
    exact h
  have key := eventually_close_of_contDiffOn hW h0W hΦ hrR hε
  filter_upwards [hW.mem_nhds h0W, key] with v hv hk η hc hr z hz
  have hzR := closedBall_subset_ball hrR hz
  have h7 := fun z (hz' : z ∈ ball (0 : ℂ) (√2)) =>
    readEx_eq (A := A) L ψ hu.continuous i hc hr (z := z) hz'
  have hz2 := hsub (ball_subset_closedBall hzR)
  have e1 : (fun z => Φ (v, z)) =ᶠ[𝓝 z] fun z => ψ (expMap L u η ((A.disc i).symm z)) := by
    filter_upwards [isOpen_ball.mem_nhds hz2] with y hy using (h7 y hy).2
  have e2 : (fun z => Φ (0, z)) =ᶠ[𝓝 z] fun z => ψ (u ((A.disc i).symm z)) := by
    filter_upwards [isOpen_ball.mem_nhds hz2] with y hy using (h3 y hy).2
  obtain ⟨h8, h9⟩ := hk z hz
  refine ⟨?_, ?_, ?_⟩
  · have h10 := (hv z (ball_subset_closedBall hzR)).2.2
    change L.ex (A.discVec i (z, readDisc i v z)) ∈ _ at h10
    rw [(h7 z hz2).1] at h10
    exact h10
  · have e3 : Φ (v, z) = ψ (expMap L u η ((A.disc i).symm z)) := e1.self_of_nhds
    have e4 : Φ (0, z) = ψ (u ((A.disc i).symm z)) := e2.self_of_nhds
    rw [← e3, ← e4]; exact h8
  · rw [← e1.fderiv_eq, ← e2.fderiv_eq]; exact h9

/-- **The same on every coordinate disc without nodal points**, for the sections of
`H^{3,δ₀}_c(S, u^*TQ)` in the norm of any separated atlas. -/
theorem eventually_close_on_new_disc (L : LocalAddition E Q)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hr : IsRegularMap (E := E) δ u) (hA : A.IsSeparated)
    (hδ : ∀ n, δ n < 2 * Real.pi)
    (φ : OpenPartialHomeomorph X.S ℂ) (hφ : P1soHolChart X φ) (ht : closedBall 0 2 ⊆ φ.target)
    (hav : Disjoint φ.source (nodalPts X)) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (him : ∀ y ∈ φ.source, u y ∈ ψ.source)
    {r : ℝ} (hr2 : r < √2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : A.sectionSpace δ h0 hmono), ∀ η : Section E X, IsContSection u η →
      IsRep η v.1 → ∀ z ∈ closedBall (0 : ℂ) r, expMap L u η (φ.symm z) ∈ ψ.source ∧
        ‖ψ (expMap L u η (φ.symm z)) - ψ (u (φ.symm z))‖ < ε ∧
        ‖fderiv ℝ (fun z => ψ (expMap L u η (φ.symm z))) z -
          fderiv ℝ (fun z => ψ (u (φ.symm z))) z‖ < ε := by
  set B := A.addDisc φ hφ ht hav ψ hψ him
  have hB : B.IsSeparated := hA.addDisc hφ ht hav hψ him
  have hdA := sectionsDense hA hr hδ h0 hmono
  have hdB := sectionsDense hB hr hδ h0 hmono
  let T := atlasIso hA hr hdA hB hdB
  obtain ⟨R, hR1, hR2⟩ := exists_between hr2
  have hs : ∀ z ∈ closedBall (0 : ℂ) R, u ((B.disc none).symm z) ∈ ψ.source := fun z hz =>
    him _ (φ.map_target (ht (closedBall_subset_closedBall (hR2.le.trans (by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num)) hz)))
  have h1 := eventually_close_on_disc (A := B) (h0 := h0) (hmono := hmono) L hu hψ none hR1 hR2
    hs hε
  have hc : Continuous fun v : A.sectionSpace δ h0 hmono => ((T 0 v).1 :
      (B.blocks δ h0 hmono) 0) := continuous_subtype_val.comp (T 0).continuous
  have hc0 : ((T 0 (0 : A.sectionSpace δ h0 hmono)).1 : (B.blocks δ h0 hmono) 0) = 0 :=
    congrArg Subtype.val (map_zero (T 0))
  have h2 := hc.tendsto (0 : A.sectionSpace δ h0 hmono)
  rw [hc0] at h2
  filter_upwards [h2.eventually h1] with v hv η hη hrep
  exact hv η hη (isRep_atlasIso hA hr hdA hB hdB hη hrep)

end HolAtlas

end GWMemoir.General
