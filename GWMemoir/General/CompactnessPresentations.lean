import GWMemoir.General.BubbleTreeUnstable

/-!
# Comparison of two presentations of a sequence by glued surfaces

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 and Remark 4.10.  Let `Y_n` be noded
surfaces which are presented in two ways as glued surfaces of the same noded surface `X`, with small disk
structures `𝒟`, `𝒟'`, parameters `c_n, c'_n → 0` and structures `k_n, k'_n → j`.  Suppose that off the nodal points
the change of the presentation is a family of maps `F_n` of `X` which converges locally uniformly to the identity.
Then it converges with all derivatives, as the maps are holomorphic, and the same is true for the inverse maps.

## Main results

* `GluedPresentation X Y`, `GluedPresentation.toGluedSeq`, `GluedSeq.presentation`.
* `GluedPresentation.exists_charts`: holomorphic charts of `Y_n` which converge to a chart of `X`.
* `GluedPresentation.CloseTo`: the condition on the change of the presentation.
* **`GluedPresentation.CloseTo.exists_smooth`**, `CloseTo.symm`: the inverse maps converge with all derivatives.
* **`GluedPresentation.CloseTo.smoothConvAt`**: the convergence of maps does not depend on the presentation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff
open Set Filter Metric Function

noncomputable section

namespace GWMemoir.General

/-! ## 1. Holomorphic functions near the identity -/

/-- Uniform convergence of holomorphic functions on a disc implies the convergence of all derivatives at the
centre. -/
lemma pointJetConv_of_holomorphic {ι : Type*} {l : Filter ι} {h : ι → ℂ → ℂ} {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hh : ∀ᶠ n in l, DifferentiableOn ℂ (h n) (ball z₀ r)) (hg : DifferentiableOn ℂ g (ball z₀ r))
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ z ∈ ball z₀ r, ‖h n z - g z‖ ≤ ε) : PointJetConv ⊤ l h g z₀ := by
  have hsm : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f (ball z₀ r) → ∀ z ∈ ball z₀ r, ContDiffAt ℂ ∞ f z :=
    fun {f} hf z hz => (hf.analyticAt (isOpen_ball.mem_nhds hz)).contDiffAt
  have hb : ∀ᶠ z in 𝓝 z₀, z ∈ ball z₀ (r / 2) := isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))
  have hsub : ball z₀ (r / 2) ⊆ ball z₀ r := ball_subset_ball (by linarith)
  refine ⟨?_, ?_, fun i _ => ?_⟩
  · filter_upwards [hh.prod_mk hb] with p hp
    exact (hsm hp.1 _ (hsub hp.2)).restrict_scalars ℝ
  · filter_upwards [hb] with z hz using (hsm hg _ (hsub hz)).restrict_scalars ℝ
  · have hc : ContinuousAt (iteratedFDeriv ℝ i g) z₀ :=
      (((hsm hg _ (mem_ball_self hr)).restrict_scalars ℝ).iteratedFDeriv_right (m := 0) (i := i)
        (by exact_mod_cast le_top)).continuousAt
    have h1 : Tendsto (fun p : ι × ℂ => iteratedFDeriv ℝ i (h p.1) p.2 - iteratedFDeriv ℝ i g p.2)
        (l ×ˢ 𝓝 z₀) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set C : ℝ := i.factorial / (r / 4) ^ i with hC
      have hCpos : 0 < C := by positivity
      filter_upwards [(hh.and (hu (ε / (2 * C)) (by positivity))).prod_mk hb] with p hp
      obtain ⟨⟨a1, a2⟩, a3⟩ := hp
      have b0 := hsub a3
      have b1 := hsm a1 _ b0
      have b2 := hsm hg _ b0
      have b3 : iteratedFDeriv ℝ i (h p.1) p.2 - iteratedFDeriv ℝ i g p.2 =
          iteratedFDeriv ℝ i (h p.1 - g) p.2 := by
        rw [iteratedFDeriv_sub_apply ((b1.restrict_scalars ℝ).of_le (by exact_mod_cast le_top))
          ((b2.restrict_scalars ℝ).of_le (by exact_mod_cast le_top))]
      have b4 : ‖iteratedFDeriv ℝ i (h p.1 - g) p.2‖ = ‖iteratedDeriv i (h p.1 - g) p.2‖ := by
        have c1 : ContDiffAt ℂ i (h p.1 - g) p.2 := (b1.sub b2).of_le (by exact_mod_cast le_top)
        have c2 := (c1.restrictScalars_iteratedFDeriv_eventuallyEq (𝕜 := ℝ)).self_of_nhds
        rw [← c2]
        change ‖(iteratedFDeriv ℂ i (h p.1 - g) p.2).restrictScalars ℝ‖ = _
        rw [ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      have b5 : closedBall p.2 (r / 4) ⊆ ball z₀ r := fun w hw => by
        rw [mem_ball] at a3 ⊢; rw [mem_closedBall] at hw
        linarith [dist_triangle w p.2 z₀]
      have b6 : DiffContOnCl ℂ (h p.1 - g) (ball p.2 (r / 4)) :=
        ((a1.sub hg).mono b5).diffContOnCl_ball subset_rfl
      have b7 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i (by positivity) b6
        (C := ε / (2 * C)) fun z hz => a2 z (b5 (sphere_subset_closedBall hz))
      rw [dist_zero_right, b3, b4]
      refine b7.trans_lt ?_
      have : (i.factorial : ℝ) * (ε / (2 * C)) / (r / 4) ^ i = ε / 2 := by
        rw [hC]; field_simp
      rw [this]; linarith
    have h2 := h1.add (hc.tendsto.comp (tendsto_snd (f := l)))
    rw [zero_add] at h2
    exact h2.congr fun p => by simp

/-- **A local homeomorphism close to the identity** on a closed disc is onto the disc of half the radius, and the
inverse is close to the identity. -/
lemma mem_target_of_close {e : OpenPartialHomeomorph ℂ ℂ} {r : ℝ} (hr : 0 < r) (hs : closedBall 0 r ⊆ e.source)
    {ε : ℝ} (hε : ε ≤ r / 4) (h : ∀ z ∈ closedBall (0 : ℂ) r, ‖e z - z‖ < ε) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (r / 2)) :
    w ∈ e.target ∧ ‖e.symm w - w‖ < ε := by
  have hmem : ∀ {z : ℂ} {t : ℝ}, z ∈ ball (0 : ℂ) t ↔ ‖z‖ < t := fun {z t} => mem_ball_zero_iff
  have hmem' : ∀ {z : ℂ} {t : ℝ}, z ∈ closedBall (0 : ℂ) t ↔ ‖z‖ ≤ t := fun {z t} => mem_closedBall_zero_iff
  have key : ball (0 : ℂ) (r / 2) ⊆ e '' ball 0 r := by
    have hc : IsPreconnected (ball (0 : ℂ) (r / 2)) := (convex_ball 0 (r / 2)).isPreconnected
    have ho : IsOpen (e '' ball 0 r) := e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hs)
    have hcl : IsClosed (e '' closedBall 0 r) :=
      ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (e.continuousOn.mono hs)).isClosed
    refine hc.subset_of_closure_inter_subset ho ⟨e 0, ?_, 0, mem_ball_self hr, rfl⟩ ?_
    · have := h 0 (mem_closedBall_self hr.le)
      rw [sub_zero] at this
      rw [hmem]; linarith
    · rintro w ⟨h1, h2⟩
      have h3 : w ∈ e '' closedBall 0 r := closure_minimal (image_mono ball_subset_closedBall) hcl h1
      obtain ⟨z, hz, rfl⟩ := h3
      refine ⟨z, ?_, rfl⟩
      have h4 := h z hz
      rw [hmem] at h2 ⊢
      have h5 : ‖z‖ ≤ ‖e z - z‖ + ‖e z‖ := by
        have := norm_sub_le (e z) (e z - z); rw [sub_sub_cancel] at this; linarith
      linarith
  obtain ⟨z, hz, rfl⟩ := key hw
  have hz' := ball_subset_closedBall hz
  refine ⟨e.map_source (hs hz'), ?_⟩
  rw [e.left_inv (hs hz'), norm_sub_rev]; exact h z hz'

/-! ## 2. Presentations -/

variable {m : ℕ} {X : NodalSurface m} {Y : ℕ → NodalSurface m}

/-- **A presentation of the noded surfaces `Y_n` as glued surfaces of `X`**, with parameters `c_n → 0` and
structures `k_n → j`. -/
structure GluedPresentation (X : NodalSurface m) (Y : ℕ → NodalSurface m) where
  𝒟 : SmallDiskStructure X
  c : ℕ → PlumbingPar X
  k : ℕ → AlmostComplexStructure E2 X.S
  agrees : ∀ n, 𝒟.AgreesOn (k n)
  iso : ∀ n, (𝒟.glueC (c n) (k n) (agrees n)).Iso (Y n)
  c_lim : ∀ x, Tendsto (fun n => (c n).at' x) atTop (𝓝 0)
  k_lim : Tendsto k atTop (𝓝 X.j)

/-- The presentation of a sequence of glued surfaces. -/
def GluedSeq.presentation (D : GluedSeq Y) : GluedPresentation D.X Y :=
  ⟨D.𝒟, D.c, D.k, D.agrees, D.iso, D.c_lim, D.k_lim⟩

namespace GluedPresentation

/-- The sequence of glued surfaces of a presentation. -/
def toGluedSeq (P : GluedPresentation X Y) : GluedSeq Y :=
  ⟨X, P.𝒟, P.c, P.k, P.agrees, P.iso, P.c_lim, P.k_lim⟩

/-- The map `X → Y_n`, on the points which survive the gluing. -/
def toY (P : GluedPresentation X Y) (n : ℕ) (p : X.S) : (Y n).S := (P.iso n).φ (P.𝒟.proj (P.c n) p)

variable (P P₁ : GluedPresentation X Y)

lemma eventually_mem_dom {p : X.S} (hp : p ∉ nodalPts X) :
    ∀ᶠ z in atTop ×ˢ 𝓝 p, z.2 ∈ P.𝒟.dom (P.c z.1) := P.toGluedSeq.eventually_mem_dom hp

/-- Near a point which is not nodal nothing is removed and nothing is identified. -/
lemma exists_injOn {p : X.S} (hp : p ∉ nodalPts X) : ∃ W, IsOpen W ∧ p ∈ W ∧
    ∀ᶠ n in atTop, W ⊆ P.𝒟.dom (P.c n) ∧ InjOn (P.𝒟.proj (P.c n)) W := by
  classical
  obtain ⟨A, hA, B, hB, h⟩ := eventually_prod_iff.1 (P.eventually_mem_dom hp)
  obtain ⟨O, hOB, hO, hpO⟩ := mem_nhds_iff.1 hB
  set F : Set X.S := ⋃ x : nodalPts X, if p ∈ P.𝒟.cdisk x 1 then ∅ else P.𝒟.cdisk x 1 with hF
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun x => by
    split_ifs
    · exact isClosed_empty
    · exact SmallDiskStructure.isClosed_cdisk x le_rfl
  have hpF : p ∉ F := fun h => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 h
    split_ifs at hx with h1
    · exact hx
    · exact h1 hx
  refine ⟨O ∩ Fᶜ, hO.inter hFc.isOpen_compl, ⟨hpO, hpF⟩, ?_⟩
  filter_upwards [hA] with n hn
  have hd : O ∩ Fᶜ ⊆ P.𝒟.dom (P.c n) := fun q hq => h hn (hOB hq.1)
  refine ⟨hd, fun q hq q' hq' he => ?_⟩
  rcases (SmallDiskStructure.proj_eq_iff (hd hq) (hd hq')).1 he with h1 | ⟨x, h1⟩
  · exact h1
  exfalso
  have key : ∀ (y : nodalPts X) (r : X.S), r ∉ F → r ∈ P.𝒟.disk y 1 → p ∈ P.𝒟.cdisk y 1 := fun y r hr hy => by
    by_contra hcon
    exact hr (mem_iUnion.2 ⟨y, by rw [if_neg hcon]; exact SmallDiskStructure.disk_subset_cdisk _ _ hy⟩)
  have h2 := key x q hq.2 h1.2.1
  have h3 := key (partner x) q' hq'.2 h1.2.2.1
  exact partner_ne x (SmallDiskStructure.eq_of_mem h3 h2)

/-- **Charts of `Y_n` which converge to a chart of `X`**: diffeomorphisms `f_n → id` and holomorphic charts `Φ_n` of
`Y_n` with `Φ_n⁻¹(z) = [f_n(φ⁻¹(z))]`. -/
theorem exists_charts {p : X.S} (hp : p ∉ nodalPts X) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : HolChart X.j φ)
    (hpφ : p ∈ φ.source) (h0 : φ p = 0) (h1 : closedBall 0 1 ⊆ φ.target) :
    ∃ (f : ℕ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ρ₀ : ℝ), 0 < ρ₀ ∧ ρ₀ ≤ 1 ∧
      (∀ q, SmoothConvAt E2 E2 atTop (fun n => f n) (fun q => q) q) ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ᶠ n in atTop,
        ∃ Φ : OpenPartialHomeomorph (Y n).S ℂ, P1soHolChart (Y n) Φ ∧ Φ.target = ball 0 ρ ∧
          (∀ z, Φ.symm z = P.toY n (f n (φ.symm z))) := by
  obtain ⟨f, k', -, h2, h3, h4, h5⟩ := exists_freeze_point (l := atTop) P.k_lim hφ one_pos h1
  obtain ⟨W, hW, hpW, hWi⟩ := P.exists_injOn hp
  have hsym : φ.symm 0 = p := by rw [← h0, φ.left_inv hpφ]
  have h0t : (0 : ℂ) ∈ φ.target := h1 (mem_closedBall_self zero_le_one)
  have h6 : ∀ᶠ z in atTop ×ˢ 𝓝 (0 : ℂ), f z.1 (φ.symm z.2) ∈ W := by
    have a1 : Tendsto (fun z : ℕ × ℂ => (z.1, φ.symm z.2)) (atTop ×ˢ 𝓝 (0 : ℂ)) (atTop ×ˢ 𝓝 p) := by
      refine tendsto_id.prodMap ?_
      have := (φ.continuousAt_symm h0t).tendsto
      rwa [hsym] at this
    exact ((h2 p).tendsto.comp a1).eventually (hW.mem_nhds hpW)
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 h6
  obtain ⟨t, ht, htB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨f, min t (1 / 4), by positivity, (min_le_right _ _).trans (by norm_num), h2, fun ρ hρ hρ' => ?_⟩
  have hρt : ρ ≤ t := hρ'.trans (min_le_left _ _)
  have hρ4 : ρ ≤ 1 / 4 := hρ'.trans (min_le_right _ _)
  filter_upwards [hA, h5, hWi] with n hn hk hWn
  have hbt : ball (0 : ℂ) ρ ⊆ φ.target := fun z hz =>
    h1 (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
  have hO : IsOpen (φ.symm '' ball 0 ρ) := φ.symm.isOpen_image_of_subset_source isOpen_ball hbt
  set χ := φ.restrOpen _ hO with hχ
  have hχs : χ.source = φ.symm '' ball 0 ρ := by
    rw [hχ, OpenPartialHomeomorph.restrOpen_source]
    refine inter_eq_right.2 ?_
    rintro _ ⟨z, hz, rfl⟩; exact φ.map_target (hbt hz)
  have hχt : χ.target = ball 0 ρ := by
    ext z
    constructor
    · intro hz
      have a1 : χ.symm z ∈ χ.source := χ.map_target hz
      rw [hχs] at a1
      obtain ⟨w, hw, hwz⟩ := a1
      have a2 : φ.symm w = φ.symm z := hwz
      rwa [φ.symm.injOn (hbt hw) hz.1 a2] at hw
    · intro hz
      exact ⟨hbt hz, ⟨z, hz, rfl⟩⟩
  have hχh : HolChart (k' n) χ := by
    have a1 := SmallDiskStructure.P1soHolChart_restrOpen (X := X) ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩ hO
    refine ⟨a1.smooth, a1.smooth_symm, fun y hy v => ?_⟩
    have a2 : (k' n).J y = X.j.J y := by
      have a3 : y ∈ φ.symm '' ball 0 ρ := hχs ▸ hy
      obtain ⟨z, hz, rfl⟩ := a3
      exact hk z (ball_subset_ball hρ4 hz)
    rw [a2]; exact a1.holo y hy v
  have hψ := hχh.compDiffeo (h3 n).symm
  set ψ := (f n).symm.toHomeomorph.toOpenPartialHomeomorph.trans χ with hψd
  have hψs : ψ.source ⊆ W := fun q hq => by
    have a1 : (f n).symm q ∈ χ.source := by simpa [hψd] using hq
    rw [hχs] at a1
    obtain ⟨z, hz, hzq⟩ := a1
    have a2 := hAB hn (htB (ball_subset_ball hρt hz))
    dsimp only at a2
    rwa [hzq, (f n).apply_symm_apply] at a2
  have hψt : ψ.target = ball 0 ρ := by
    rw [hψd, OpenPartialHomeomorph.trans_target, hχt]
    exact inter_eq_left.2 fun z _ => mem_univ _
  have hd : ψ.source ⊆ P.𝒟.dom (P.c n) := hψs.trans hWn.1
  have hi : InjOn (P.𝒟.proj (P.c n)) ψ.source := hWn.2.mono hψs
  have hΨ := SmallDiskStructure.pushChart_hol hd hi (P.agrees n) ⟨hψ.smooth, hψ.smooth_symm, hψ.holo⟩
  have hΦ := iso_holChart₂ (P.iso n).symm hΨ
  refine ⟨_, hΦ, ?_, fun z => rfl⟩
  rw [OpenPartialHomeomorph.trans_target, SmallDiskStructure.pushChart_target, hψt]
  exact inter_eq_left.2 fun z _ => mem_univ _

/-! ## 3. The change of the presentation -/

/-- **The change from `P` to `P₁` converges to the identity**, locally uniformly off the nodal points. -/
def CloseTo : Prop := ∀ p, p ∉ nodalPts X → ∃ F : ℕ × X.S → X.S, Tendsto F (atTop ×ˢ 𝓝 p) (𝓝 p) ∧
  ∀ᶠ z in atTop ×ˢ 𝓝 p, P₁.toY z.1 (F z) = P.toY z.1 z.2

variable {P P₁}

/-- **The inverse change of the presentation converges to the identity with all derivatives.** -/
theorem CloseTo.exists_smooth (h : P.CloseTo P₁) {p : X.S} (hp : p ∉ nodalPts X) :
    ∃ G : ℕ → X.S → X.S, SmoothConvAt E2 E2 atTop G (fun q => q) p ∧
      ∀ᶠ z in atTop ×ˢ 𝓝 p, P.toY z.1 (G z.1 z.2) = P₁.toY z.1 z.2 := by
  classical
  have hno : (nodalPts X)ᶜ ∈ 𝓝 p := (nodalFinite X).isClosed.isOpen_compl.mem_nhds hp
  obtain ⟨φ, hφ, hpφ, h0, h1, hφn⟩ := exists_unit_chart (k := X.j) p hno
  obtain ⟨f, ρ₁, hρ₁, hρ₁', hf, hΦ⟩ := P.exists_charts hp hφ hpφ h0 h1
  obtain ⟨f₁, ρ₂, hρ₂, hρ₂', hf₁, hΦ₁⟩ := P₁.exists_charts hp hφ hpφ h0 h1
  set ρ := min ρ₁ ρ₂ with hρd
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans hρ₁'
  replace hΦ := hΦ ρ hρ (min_le_left _ _)
  replace hΦ₁ := hΦ₁ ρ hρ (min_le_right _ _)
  have hbt : ball (0 : ℂ) ρ ⊆ φ.target := fun z hz =>
    h1 (closedBall_subset_closedBall hρ1 (ball_subset_closedBall hz))
  -- the transition maps
  set good : ℕ → OpenPartialHomeomorph ℂ ℂ → Prop := fun n e =>
    e.source ⊆ ball 0 ρ ∧ e.target ⊆ ball 0 ρ ∧ (∀ z ∈ e.source, P₁.toY n (f₁ n (φ.symm (e z))) = P.toY n (f n (φ.symm z))) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, ∀ w ∈ ball (0 : ℂ) ρ, P₁.toY n (f₁ n (φ.symm w)) = P.toY n (f n (φ.symm z)) →
        z ∈ e.source ∧ e z = w) ∧ DifferentiableOn ℂ e.symm e.target with hgood
  have hex : ∀ᶠ n in atTop, ∃ e, good n e := by
    filter_upwards [hΦ, hΦ₁] with n ⟨Φ, a1, a2, a3⟩ ⟨Φ₁, b1, b2, b3⟩
    refine ⟨Φ.symm.trans Φ₁, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      rw [← a2]; exact hz.1
    · intro z hz
      rw [OpenPartialHomeomorph.trans_target] at hz
      rw [← b2]; exact hz.1
    · intro z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      change P₁.toY n (f₁ n (φ.symm (Φ₁ (Φ.symm z)))) = _
      rw [← b3, ← a3, Φ₁.left_inv hz.2]
    · intro z hz w hw he
      rw [← b3, ← a3] at he
      have c1 : Φ.symm z ∈ Φ₁.source := he ▸ Φ₁.map_target (b2.symm ▸ hw)
      refine ⟨?_, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        exact ⟨by rw [OpenPartialHomeomorph.symm_source, a2]; exact hz, c1⟩
      · change Φ₁ (Φ.symm z) = w
        rw [← he, Φ₁.right_inv (b2.symm ▸ hw)]
    · intro z hz
      rw [OpenPartialHomeomorph.trans_target] at hz
      exact (p1ua_trans_analyticAt b1 a1 hz.1 hz.2).differentiableAt.differentiableWithinAt
  obtain ⟨e, he⟩ : ∃ e : ℕ → OpenPartialHomeomorph ℂ ℂ, ∀ᶠ n in atTop, good n (e n) := by
    refine ⟨fun n => if h : ∃ e, good n e then h.choose else OpenPartialHomeomorph.refl ℂ, ?_⟩
    filter_upwards [hex] with n hn
    rw [dif_pos hn]; exact hn.choose_spec
  -- the transition maps are close to the identity
  have hclose : ∀ ε : ℝ, 0 < ε → ∀ z₀ ∈ ball (0 : ℂ) ρ, ∀ᶠ z in atTop ×ˢ 𝓝 z₀,
      z.2 ∈ (e z.1).source ∧ ‖e z.1 z.2 - z.2‖ < ε := by
    intro ε hε z₀ hz₀
    set p₀ := φ.symm z₀ with hp₀
    have hp₀s : p₀ ∈ φ.source := φ.map_target (hbt hz₀)
    have hφp : φ p₀ = z₀ := φ.right_inv (hbt hz₀)
    obtain ⟨F, hF, hFe⟩ := h p₀ (hφn hp₀s)
    have b1 : Tendsto (fun z : ℕ × ℂ => (z.1, φ.symm z.2)) (atTop ×ˢ 𝓝 z₀) (atTop ×ˢ 𝓝 p₀) :=
      tendsto_id.prodMap (φ.continuousAt_symm (hbt hz₀)).tendsto
    have b2 : Tendsto (fun z : ℕ × ℂ => (z.1, f z.1 (φ.symm z.2))) (atTop ×ˢ 𝓝 z₀) (atTop ×ˢ 𝓝 p₀) :=
      tendsto_fst.prodMk ((hf p₀).tendsto.comp b1)
    have b3 : Tendsto (fun z : ℕ × ℂ => (f₁ z.1).symm (F (z.1, f z.1 (φ.symm z.2)))) (atTop ×ˢ 𝓝 z₀) (𝓝 p₀) :=
      (tendsto_symm_of_tendsto_id hf₁ p₀).comp (tendsto_fst.prodMk (hF.comp b2))
    have b4 : Tendsto (fun z : ℕ × ℂ => φ ((f₁ z.1).symm (F (z.1, f z.1 (φ.symm z.2))))) (atTop ×ˢ 𝓝 z₀) (𝓝 z₀) := by
      have := (φ.continuousAt hp₀s).tendsto.comp b3
      rwa [hφp] at this
    have b5 : ∀ᶠ z in atTop ×ˢ 𝓝 z₀,
        ‖φ ((f₁ z.1).symm (F (z.1, f z.1 (φ.symm z.2)))) - z.2‖ < ε := by
      have := (b4.sub (tendsto_snd (f := (atTop : Filter ℕ)) (g := 𝓝 z₀))).norm
      rw [sub_self, norm_zero] at this
      exact this.eventually (gt_mem_nhds hε)
    filter_upwards [he.prod_inl _, (tendsto_snd (f := (atTop : Filter ℕ))).eventually (isOpen_ball.mem_nhds hz₀),
      b4.eventually (isOpen_ball.mem_nhds hz₀), b2.eventually hFe, b5,
      b3.eventually (φ.open_source.mem_nhds hp₀s)] with z c1 c2 c3 c4 c5 c6
    obtain ⟨-, -, -, c7, -⟩ := c1
    have c8 := c7 z.2 c2 _ c3 (by
      rw [φ.left_inv c6, (f₁ z.1).apply_symm_apply]; exact c4)
    exact ⟨c8.1, by rw [c8.2]; exact c5⟩
  -- uniformly on a smaller disc
  set r := ρ / 2 with hr
  have hr0 : 0 < r := half_pos hρ
  have hrb : closedBall (0 : ℂ) r ⊆ ball 0 ρ := closedBall_subset_ball (half_lt_self hρ)
  have hunif : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) r, z ∈ (e n).source ∧ ‖e n z - z‖ < ε := by
    intro ε hε
    refine (isCompact_closedBall (0 : ℂ) r).induction_on (p := fun K => ∀ᶠ n in atTop, ∀ z ∈ K,
      z ∈ (e n).source ∧ ‖e n z - z‖ < ε) (by simp) (fun s t hst ht => ht.mono fun n hn z hz => hn z (hst hz))
      (fun s t hs ht => ?_) fun z hz => ?_
    · filter_upwards [hs, ht] with n a b z hz using hz.elim (a z) (b z)
    · obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 (hclose ε hε z (hrb hz))
      exact ⟨{w | B w}, mem_nhdsWithin_of_mem_nhds hB, hA.mono fun n hn w hw => hAB hn hw⟩
  have hinv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w ∈ ball (0 : ℂ) (r / 2),
      w ∈ (e n).target ∧ ‖(e n).symm w - w‖ < ε := by
    intro ε hε
    filter_upwards [hunif (min ε (r / 4)) (by positivity)] with n hn w hw
    have := mem_target_of_close hr0 (fun z hz => (hn z hz).1) (min_le_right _ _) (fun z hz => (hn z hz).2) hw
    exact ⟨this.1, this.2.trans_le (min_le_left _ _)⟩
  have hjet : PointJetConv ⊤ atTop (fun n => (e n).symm) (fun z => z) (0 : ℂ) := by
    refine pointJetConv_of_holomorphic (half_pos hr0) ?_ differentiableOn_id fun ε hε => ?_
    · filter_upwards [he, hinv 1 one_pos] with n ⟨_, _, _, _, a⟩ b using a.mono fun w hw => (b w hw).1
    · filter_upwards [hinv ε hε] with n hn w hw using (hn w hw).2.le
  -- the maps
  have hsym : φ.symm 0 = p := by rw [← h0, φ.left_inv hpφ]
  have h0t : (0 : ℂ) ∈ φ.target := h1 (mem_closedBall_self zero_le_one)
  refine ⟨fun n q => f n (φ.symm ((e n).symm (φ ((f₁ n).symm q)))), ?_, ?_⟩
  · have a1 : SmoothConvAt E2 E2 atTop (fun n => (f₁ n).symm) (fun q => q) p := smoothConvAt_symm_id hf₁ p
    have a2 : SmoothConvAt E2 ℂ (atTop : Filter ℕ) (fun _ => φ) φ p := smoothConvAt_const (by
      filter_upwards [φ.open_source.mem_nhds hpφ] with q hq using hφ.smooth q hq)
    have a3 : SmoothConvAt ℂ ℂ atTop (fun n => (e n).symm) (fun z => z) (φ p) := by
      rw [h0]; exact smoothConvAt_iff_pointJetConv.2 hjet
    have a4 : SmoothConvAt ℂ E2 (atTop : Filter ℕ) (fun _ => φ.symm) φ.symm (φ p) := smoothConvAt_const (by
      rw [h0]
      filter_upwards [φ.open_target.mem_nhds h0t] with z hz using hφ.smooth_symm z hz)
    have a5 := SmoothConvAt.comp (g := fun q => q) (g₂ := φ) a2 a1
    have a6 := SmoothConvAt.comp (g := φ) (g₂ := fun z => z) a3 a5
    have a7 := SmoothConvAt.comp (g := φ) (g₂ := φ.symm) a4 a6
    have a8 := SmoothConvAt.comp (g := fun q => φ.symm (φ q)) (g₂ := fun q => q) (f₂ := fun n => f n) (hf _) a7
    refine a8.congr (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [φ.open_source.mem_nhds hpφ] with q hq using (φ.left_inv hq).symm
  · have b1 : Tendsto (fun z : ℕ × X.S => (f₁ z.1).symm z.2) (atTop ×ˢ 𝓝 p) (𝓝 p) := tendsto_symm_of_tendsto_id hf₁ p
    have b2 : Tendsto (fun z : ℕ × X.S => φ ((f₁ z.1).symm z.2)) (atTop ×ˢ 𝓝 p) (𝓝 0) := by
      have := (φ.continuousAt hpφ).tendsto.comp b1
      rwa [h0] at this
    filter_upwards [he.prod_inl _, (hinv 1 one_pos).prod_inl _, b1.eventually (φ.open_source.mem_nhds hpφ),
      b2.eventually (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr0)))] with z c1 c2 c3 c4
    obtain ⟨-, -, c5, -, -⟩ := c1
    have c6 := (c2 _ c4).1
    have c7 := c5 _ ((e z.1).map_target c6)
    rw [(e z.1).right_inv c6, φ.left_inv c3, (f₁ z.1).apply_symm_apply] at c7
    exact c7.symm
where
  nodalFinite (X : NodalSurface m) : (nodalPts X).Finite := by
    have : Finite (nodalPts X) := inferInstance
    exact Set.toFinite _

theorem CloseTo.symm (h : P.CloseTo P₁) : P₁.CloseTo P := fun p hp => by
  obtain ⟨G, h1, h2⟩ := h.exists_smooth hp
  exact ⟨fun z => G z.1 z.2, h1.tendsto, h2⟩

/-- **The convergence of maps with all derivatives does not depend on the presentation.** -/
theorem CloseTo.smoothConvAt {E Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Q]
    [ChartedSpace E Q] (h : P.CloseTo P₁) {p : X.S} (hp : p ∉ nodalPts X) {U : ∀ n, (Y n).S → Q} {V : X.S → Q}
    (hU : SmoothConvAt E2 E atTop (fun n q => U n (P.toY n q)) V p) :
    SmoothConvAt E2 E atTop (fun n q => U n (P₁.toY n q)) V p := by
  obtain ⟨G, h1, h2⟩ := h.exists_smooth hp
  refine (SmoothConvAt.comp (g := fun q => q) (f₂ := fun n q => U n (P.toY n q)) hU h1).congr ?_
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [h2] with z hz using congrArg (U z.1) hz.symm

end GluedPresentation

end GWMemoir.General
