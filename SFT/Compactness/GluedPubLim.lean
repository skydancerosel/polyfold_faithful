import SFT.Compactness.GluedPubMap
import SFT.Compactness.LimitData

/-!
# Convergence in the sense of the compactness theorem from the plumbing data

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 4.5 (CRS1, CRS2), 7.3 (CHC1, CHC2) and 10.2.  The domains `Y_n` of buildings `B_n` are glued surfaces of the domain `X` of `B`, with
parameters `c_n → 0` and structures `k_n → j` (`GluedSeq`).

* `rayF θ`, `neckF c θ`: the filters `w → 0`, `w / |w| → θ`, and `n → ∞`, `w → 0`, `|w|² ≥ |c_n|`, `w / |w| → θ`.
* `PlumbConv`: the hypotheses: the special points and the floors correspond, the angles converge, `u_n → u` and `a_n - s_n → a` locally uniformly off the punctures and the nodal points, and at these points `u_n` has limits along the directions, uniformly on the
  necks.
* `PlumbConv.map`, `PlumbConv.str`, `PlumbConv.u_lim`, `PlumbConv.a_lim`: P1 and P2, P3, P4, P5.
* **`PlumbConv.pubLim`**: `B_n → B` in the sense of `PubLim`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General GWMemoir.General.SmallDiskStructure

noncomputable section

namespace SFT.Compactness

/-! ## 1. Filters at a point with a direction -/

/-- `w → 0`, `w ≠ 0`, `w / |w| → θ`. -/
def rayF (θ : Circle) : Filter ℂ := 𝓝[≠] 0 ⊓ comap dirOf (𝓝 (θ : ℂ))

/-- **One half of the neck** `z w = c_n`: `n → ∞`, `w → 0`, `w ≠ 0`, `|w| ≥ √|c_n|`, `w / |w| → θ`. -/
def neckF (c : ℕ → ℂ) (θ : Circle) : Filter (ℕ × ℂ) := (atTop ×ˢ rayF θ) ⊓ 𝓟 {p | √‖c p.1‖ ≤ ‖p.2‖}

theorem tendsto_dirOf_rayF (θ : Circle) : Tendsto dirOf (rayF θ) (𝓝 (θ : ℂ)) := tendsto_comap.mono_left inf_le_right

theorem rayF_le (θ : Circle) : rayF θ ≤ 𝓝[≠] 0 := inf_le_left

theorem neckF_zero (θ : Circle) : neckF (fun _ => 0) θ = atTop ×ˢ rayF θ := inf_eq_left.2 (by
  refine le_principal_iff.2 (Eventually.of_forall fun p => ?_)
  change √‖(0 : ℂ)‖ ≤ ‖p.2‖
  rw [norm_zero, Real.sqrt_zero]; exact norm_nonneg _)

/-- A property which holds on the neck holds for fixed `w` and all large `n`. -/
theorem eventually_neckF {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) {θ : Circle} {P : ℕ × ℂ → Prop} (h : ∀ᶠ p in neckF c θ, P p) : ∀ᶠ w in rayF θ, ∀ᶠ n in atTop, P (n, w) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (mem_inf_principal.1 h)
  filter_upwards [hB, rayF_le θ self_mem_nhdsWithin] with w hw hw0
  have h1 : Tendsto (fun n => √‖c n‖) atTop (𝓝 0) := by simpa using hc.norm.sqrt
  filter_upwards [hA, h1.eventually (gt_mem_nhds (norm_pos_iff.2 hw0))] with n hn hn' using hAB (Set.mk_mem_prod hn hw) hn'.le

/-- **All directions together**: the circle is compact. -/
theorem eventually_of_rayF {ι : Type*} {l : Filter ι} {P : ι × ℂ → Prop} (h : ∀ θ, ∀ᶠ p in l ×ˢ rayF θ, P p) : ∀ᶠ p in l ×ˢ 𝓝[≠] (0 : ℂ), P p := by
  refine mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have h1 : Tendsto (fun p : ι × ℂ => p.2) 𝒰 (𝓝[≠] 0) := tendsto_snd.mono_left h𝒰
  have h2 : ∀ᶠ w in map (fun p : ι × ℂ => dirOf p.2) 𝒰, w ∈ Metric.sphere (0 : ℂ) 1 := eventually_map.2 (by
    filter_upwards [h1.eventually self_mem_nhdsWithin] with p hp
    have hp' : ‖p.2‖ ≠ 0 := norm_ne_zero_iff.2 hp
    rw [mem_sphere_zero_iff_norm, dirOf, norm_div, Complex.norm_real, norm_norm, div_self hp'])
  obtain ⟨θ, hθ, h3⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map fun p : ι × ℂ => dirOf p.2) (le_principal_iff.2 h2)
  have hθ' : θ ∈ Submonoid.unitSphere ℂ := hθ
  have h4 : (𝒰 : Filter (ι × ℂ)) ≤ l ×ˢ rayF ⟨θ, hθ'⟩ := by
    refine le_inf (h𝒰.trans inf_le_left) ?_
    rw [← tendsto_iff_comap]
    exact tendsto_inf.2 ⟨h1, tendsto_comap_iff.2 h3⟩
  exact h4 (h _)

/-- **The limits have the same boundary values**: if `F(n, w) → v` on the neck and `F(n, w) → L(w)` for `n → ∞`, then `L(w)` is near `v`. -/
theorem eventually_lim_close {T : Type*} {G : Filter T} {F : ℕ → T → ℝ} {L : T → ℝ} {v ε : ℝ} (h : ∀ᶠ w in G, ∀ᶠ n in atTop, |F n w - v| ≤ ε) (hL : ∀ᶠ w in G, Tendsto (fun n => F n w) atTop (𝓝 (L w))) :
    ∀ᶠ w in G, |L w - v| ≤ ε := by
  filter_upwards [h, hL] with w h1 h2 using le_of_tendsto ((h2.sub_const v).abs) h1

/-- The map `stretch` leads to the neck. -/
theorem tendsto_stretch_neckF {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) {σ δ : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝 0)) (θ : Circle) :
    Tendsto (fun p : ℕ × ℂ => (p.1, stretch √‖c p.1‖ (σ p.1) (δ p.1) p.2)) (atTop ×ˢ rayF θ) (neckF c θ) := by
  have hα : ∀ n, 0 ≤ √‖c n‖ := fun n => Real.sqrt_nonneg _
  have hα0 : Tendsto (fun n => √‖c n‖) atTop (𝓝 0) := by simpa using hc.norm.sqrt
  have hne : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ rayF θ, p.2 ≠ 0 := tendsto_snd.eventually (rayF_le θ self_mem_nhdsWithin)
  have h0 : Tendsto (fun p : ℕ × ℂ => stretch √‖c p.1‖ (σ p.1) (δ p.1) p.2) (atTop ×ˢ rayF θ) (𝓝 0) :=
    (tendsto_stretch hα hα0).mono_left (prod_mono le_rfl ((rayF_le θ).trans nhdsWithin_le_nhds))
  refine tendsto_inf.2 ⟨tendsto_fst.prodMk (tendsto_inf.2 ⟨tendsto_nhdsWithin_iff.2 ⟨h0, ?_⟩, tendsto_comap_iff.2 ?_⟩), tendsto_principal.2 ?_⟩
  · filter_upwards [hne] with p hp using stretch_ne (hα _) hp
  · exact tendsto_dirOf_stretch hα hσ tendsto_fst hne ((tendsto_dirOf_rayF θ).comp tendsto_snd)
  · filter_upwards [hne] with p hp using (lt_norm_stretch (hα p.1) hp).le

/-! ## 2. The hypotheses -/

section Main

variable {m : ℕ} {Y : ℕ → NodalSurface m}

/-- The coordinate of `Y_n` at the image of the nodal point `x` of `X`, for `c_n(x) = 0`: it takes the value `z` at the image of the point with the coordinate `z`, `|z| < 1`. -/
def nodeChartY (D : GluedSeq Y) (n : ℕ) (x : nodalPts D.X) : OpenPartialHomeomorph (Y n).S ℂ := (D.iso n).symm.φ.toHomeomorph.toOpenPartialHomeomorph.trans (D.𝒟.annulusChart (D.c n) x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {N : ℕ} {H : StableHamiltonian E Q N}

/-- **The hypotheses on the sequence**, in the notation of `GluedSeq`: `toY n` is the map from `X` to `Y_n`.  The numbers `ρ n x` are `c_n(x) / |c_n(x)|` at a resolved pair, and the number of the angle of `B_n` at a pair between two floors; `r x` is the limit.
The shift of the floor `j` of `B` is `s j n`, and `g j` is its floor in `B_n`. -/
structure PlumbConv (D : GluedSeq Y) (B : BuildingData H (NodedSurface.ofNodal D.X)) (Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))) (r : nodalPts D.X → Circle) (ρ : ℕ → nodalPts D.X → Circle) (g : ℕ → ℕ) (s : ℕ → ℕ → ℝ) : Prop where
  marked : B.neg ∪ B.mark ∪ B.pos ⊆ range D.X.marked
  neg : ∀ᶠ n in atTop, (Bn n).neg = D.toY n '' B.neg
  mark : ∀ᶠ n in atTop, (Bn n).mark = D.toY n '' B.mark
  pos : ∀ᶠ n in atTop, (Bn n).pos = D.toY n '' B.pos
  r_symm : ∀ x, r (partner x) = r x
  ρ_symm : ∀ n x, ρ n (partner x) = ρ n x
  ρ_lim : ∀ x, Tendsto (fun n => ρ n x) atTop (𝓝 (r x))
  phase : ∀ n x, (D.c n).at' x ≠ 0 → (D.c n).at' x = (‖(D.c n).at' x‖ : ℂ) * ρ n x
  angle : ∀ x : nodalPts D.X, B.IsIface x.1 (partner x).1 → AngleNum (NodedSurface.ofNodal D.X) (B.angle x.1 (partner x).1) (D.𝒟.chart x) (D.𝒟.chart (partner x)) x.1 (partner x).1 (r x)
  angle_n : ∀ᶠ n in atTop, ∀ x : nodalPts D.X, (D.c n).at' x = 0 → (Bn n).IsIface (D.toY n x.1) (D.toY n (partner x).1) →
    AngleNum (NodedSurface.ofNodal (Y n)) ((Bn n).angle (D.toY n x.1) (D.toY n (partner x).1)) (nodeChartY D n x) (nodeChartY D n (partner x)) (D.toY n x.1) (D.toY n (partner x).1) (ρ n x)
  /-- the floors -/
  g_zero : g 0 = 0
  g_succ : ∀ j < B.top, g (j + 1) = g j ∨ g (j + 1) = g j + 1
  g_top : ∀ᶠ n in atTop, (Bn n).top = g B.top
  floor_const : IsLocallyConstant B.floor
  floor : ∀ᶠ n in atTop, ∀ q ∈ D.𝒟.dom (D.c n), q ∉ nodalPts D.X → (Bn n).floor (D.toY n q) = g (B.floor q)
  /-- the convergence off the punctures and the nodal points -/
  conv_u : ∀ q ∉ nodalPts D.X, q ∉ B.punct → Tendsto (fun p : ℕ × D.X.S => (Bn p.1).u (D.toY p.1 p.2)) (atTop ×ˢ 𝓝 q) (𝓝 (B.u q))
  conv_a : ∀ q ∉ nodalPts D.X, q ∉ B.punct → Tendsto (fun p : ℕ × D.X.S => (Bn p.1).a (D.toY p.1 p.2) - s (B.floor q) p.1) (atTop ×ˢ 𝓝 q) (𝓝 (B.a q))
  /-- the convergence on the necks and at the punctures -/
  neck : ∀ x : nodalPts D.X, ∃ l : Circle → Q, ∀ θ, Tendsto (fun p : ℕ × ℂ => (Bn p.1).u (D.toY p.1 (D.𝒟.pt x p.2))) (neckF (fun n => (D.c n).at' x) θ) (𝓝 (l θ))
  punct : ∀ q ∈ B.punct, q ∉ nodalPts D.X → ∃ (χ : OpenPartialHomeomorph D.X.S ℂ) (l : Circle → Q), (NodedSurface.ofNodal D.X).IsHolChart χ q ∧
    ∀ θ, Tendsto (fun p : ℕ × ℂ => (Bn p.1).u (D.toY p.1 (χ.symm p.2))) (atTop ×ˢ rayF θ) (𝓝 (l θ))

/-! ## 3. The maps `φ_n` -/

/-- The projection to the glued surface is holomorphic. -/
theorem GlueOne.toZ_holo {X Z : NodalSurface m} (G : GlueOne X Z) {p : X.S} (hp : p ∈ G.𝒟.dom G.c) (v : E2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.toZ p : E2 →L[ℝ] E2) (G.k.J p v) = Z.j.J (G.toZ p) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.toZ p : E2 →L[ℝ] E2) v) := by
  have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.toZ p = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.iso.φ (G.𝒟.proj G.c p)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (G.𝒟.proj G.c) p) :=
    mfderiv_comp p ((G.iso.φ.contMDiff _).mdifferentiableAt (by simp)) (GluingRel.mdifferentiableAt_proj (G := G.𝒟.plumb G.c) hp)
  rw [h3]
  have h1 := proj_holo (𝒟 := G.𝒟) (c := G.c) G.agrees hp v
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T ((G.𝒟.plumb G.c).dproj p v)) (G.iso.holo (G.𝒟.proj G.c p))
  exact (congrArg (fun w : E2 => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) G.iso.φ (G.𝒟.proj G.c p) : E2 →L[ℝ] E2) w) h1).trans h2

namespace PlumbConv

variable {D : GluedSeq Y} {B : BuildingData H (NodedSurface.ofNodal D.X)} {Bn : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {r : nodalPts D.X → Circle} {ρ : ℕ → nodalPts D.X → Circle} {g : ℕ → ℕ} {s : ℕ → ℕ → ℝ}
  (h : PlumbConv D B Bn r ρ g s)
include h

/-- The data for one `n`; the angle at `x` is half the angle from `r x` to `ρ n x`, and the turn takes place in the disc of radius `1 / (n + 2)`. -/
def one (n : ℕ) : GlueOne D.X (Y n) where
  𝒟 := D.𝒟
  c := D.c n
  k := D.k n
  agrees := D.agrees n
  iso := D.iso n
  τ x := Complex.arg ((ρ n x / r x : Circle) : ℂ) / 2
  ζ := 1 / ((n : ℝ) + 2)
  r := r
  τ_symm x := by rw [h.r_symm, h.ρ_symm]
  phase x hx := by
    rw [mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg, div_mul_cancel]; exact h.phase n x hx

theorem one_exp (n : ℕ) (x : nodalPts D.X) : Circle.exp (2 * (h.one n).τ x) * (h.one n).r x = ρ n x := by
  change Circle.exp (2 * (Complex.arg ((ρ n x / r x : Circle) : ℂ) / 2)) * r x = _
  rw [mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg, div_mul_cancel]

theorem tendsto_τ (x : nodalPts D.X) : Tendsto (fun n => (h.one n).τ x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ρ n x / r x) atTop (𝓝 1) := by
    have := (h.ρ_lim x).div_const' (r x); rwa [div_self'] at this
  have h2 : Tendsto (fun n => ((ρ n x / r x : Circle) : ℂ)) atTop (𝓝 1) := (continuous_subtype_val.tendsto (1 : Circle)).comp h1
  have h3 := (Complex.continuousAt_arg (x := 1) (by simp)).tendsto.comp h2
  rw [Complex.arg_one] at h3
  have h4 := h3.div_const 2
  rw [zero_div] at h4
  exact h4

theorem tendsto_α (x : nodalPts D.X) : Tendsto (fun n => (h.one n).α x) atTop (𝓝 0) := by
  have h1 := (D.c_lim x).norm.sqrt
  rwa [norm_zero, Real.sqrt_zero] at h1

theorem tendsto_ζ : Tendsto (fun n => (h.one n).ζ) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem ζ_pos (n : ℕ) : 0 < (h.one n).ζ := by change (0 : ℝ) < 1 / ((n : ℝ) + 2); positivity

theorem eventually_far (x : nodalPts D.X) {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop, farR (h.one n).α (h.one n).ζ x < t := by
  have h1 : Tendsto (fun n => cutK * (h.one n).α x) atTop (𝓝 0) := by simpa using (h.tendsto_α x).const_mul cutK
  filter_upwards [h1.eventually (gt_mem_nhds ht), h.tendsto_ζ.eventually (gt_mem_nhds ht)] with n h2 h3 using max_lt h2 h3

theorem small : ∀ᶠ n in atTop, SmallRadii (h.one n).α (h.one n).ζ := by
  filter_upwards [eventually_all.2 fun x => h.eventually_far x one_pos, h.tendsto_ζ.eventually (gt_mem_nhds one_pos)] with n h1 h2
  exact ⟨(h.one n).α_nonneg, fun x => (le_max_left _ _).trans_lt (h1 x), h.ζ_pos n, h2⟩

/-- **Near a point which is not nodal** `φ_n` is the map `toY n`, for large `n`. -/
theorem eventually_φ {q : D.X.S} (hq : q ∉ nodalPts D.X) : ∀ᶠ p in atTop ×ˢ 𝓝 q, (h.one p.1).φ p.2 = D.toY p.1 p.2 := by
  have h1 : ∀ x : nodalPts D.X, ∀ᶠ p : ℕ × D.X.S in atTop ×ˢ 𝓝 q, p.2 ∉ D.𝒟.disk x (farR (h.one p.1).α (h.one p.1).ζ x) := fun x => by
    obtain ⟨t, ht, ht1, h2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ q ∉ D.𝒟.cdisk x t := by
      by_cases h3 : q ∈ D.𝒟.cdisk x 1
      · have h4 := norm_pos_iff.2 (chart_ne_zero h3 hq)
        refine ⟨min 1 (‖D.𝒟.chart x q‖ / 2), by positivity, min_le_left _ _, fun h5 => ?_⟩
        have h6 := h5.2.trans (min_le_right _ _)
        linarith
      · exact ⟨1, one_pos, le_rfl, h3⟩
    have h3 : ∀ᶠ q' in 𝓝 q, q' ∉ D.𝒟.cdisk x t := (isClosed_cdisk x ht1).isOpen_compl.mem_nhds h2
    filter_upwards [tendsto_fst.eventually (h.eventually_far x ht), tendsto_snd.eventually h3] with p h4 h5 h6
    exact h5 (cdisk_mono h4.le (disk_subset_cdisk _ _ h6))
  filter_upwards [eventually_all.2 h1, tendsto_fst.eventually h.small] with p h2 h3
  exact congrArg (h.one p.1).toZ (discMap_of_far h3 h2)

/-! ## 4. P1, P2, P3 -/

/-- **P1 and P2.** -/
theorem map : ∀ᶠ n in atTop, PubMap B (Bn n) (chartAtNode D.𝒟) (matchAt r) (h.one n).φ (h.one n).gl (h.one n).circAt (D.toY n) := by
  filter_upwards [h.small, h.neg, h.mark, h.pos, h.angle_n] with n h1 h2 h3 h4 h5
  refine (h.one n).pubMap h1 h2 h3 h4 h.marked fun x hx hi => ?_
  rw [h.one_exp]; exact h5 x hx hi

/-- **P3**: the structures converge at each point which is not nodal. -/
theorem str (q : D.X.S) (hq : q ∉ nodalPts D.X) : StrConvAt (X := NodedSurface.ofNodal D.X) (Zn := fun n => NodedSurface.ofNodal (Y n)) (fun n => (h.one n).φ) q := fun ψ hψ => by
  have hψ' : HolChart D.X.j ψ := by
    have : Nonempty (NodedSurface.ofNodal D.X).S := ⟨q⟩
    exact ⟨hψ.holChart.smooth, hψ.holChart.smooth_symm, hψ.holChart.holo⟩
  have h0 : (0 : ℂ) ∈ ψ.target := hψ.2.1 ▸ ψ.map_source hψ.1
  have hs0 : ψ.symm 0 = q := by rw [← hψ.2.1]; exact ψ.left_inv hψ.1
  have hc : Tendsto ψ.symm (𝓝 0) (𝓝 q) := by
    have := (ψ.continuousAt_symm h0).tendsto; rwa [hs0] at this
  refine ⟨fun n => readE ψ (D.k n).J, ?_, ?_⟩
  · obtain ⟨A, hA, O, hO, hAO⟩ := eventually_prod_iff.1 ((h.eventually_φ hq).and (D.eventually_mem_dom hq))
    filter_upwards [tendsto_fst.eventually hA, tendsto_snd.eventually ((ψ.open_target.eventually_mem h0).and (hc.eventually (eventually_eventually_nhds.2 hO)))] with p hp1 hp2 w
    obtain ⟨hp3, hp4⟩ := hp2
    have hp5 : ψ.symm p.2 ∈ ψ.source := ψ.map_target hp3
    have hd := (hAO hp1 hp4.self_of_nhds).2
    have e1 : (fun z => (h.one p.1).φ (ψ.symm z)) =ᶠ[𝓝 p.2] fun z => (h.one p.1).toZ (ψ.symm z) := by
      filter_upwards [(ψ.continuousAt_symm hp3).eventually hp4] with z hz using (hAO hp1 hz).1
    let T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (h.one p.1).toZ (ψ.symm p.2)
    let T' : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => (h.one p.1).φ (ψ.symm z)) p.2
    have e2 : T' = T.comp (dci ψ (ψ.symm p.2)) := by
      change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) (fun z => (h.one p.1).φ (ψ.symm z)) p.2 = _
      have e0 : dci ψ (ψ.symm p.2) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ψ.symm p.2 := by unfold dci; rw [ψ.right_inv hp3]
      rw [e1.mfderiv_eq, e0]
      exact mfderiv_comp p.2 (((h.one p.1).contMDiffAt_toZ hd).mdifferentiableAt (by simp)) ((hψ'.smooth_symm _ hp3).mdifferentiableAt (by simp))
    have e3 : (h.one p.1).φ (ψ.symm p.2) = (h.one p.1).toZ (ψ.symm p.2) := (hAO hp1 hp4.self_of_nhds).1
    have e4 : dci ψ (ψ.symm p.2) (readE ψ (D.k p.1).J p.2 w) = (D.k p.1).J (ψ.symm p.2) (dci ψ (ψ.symm p.2) w) := hψ'.smoothChart.dci_dc hp5 _
    have e5 := (h.one p.1).toZ_holo hd (dci ψ (ψ.symm p.2) w)
    have e6 : ∀ v : ℂ, T' v = T (dci ψ (ψ.symm p.2) v) := fun v =>
      congrArg (fun T : ℂ →L[ℝ] E2 => T v) e2
    refine (e6 _).trans (((congrArg T e4).trans e5).trans ?_)
    change (Y p.1).j.J _ _ = (Y p.1).j.J _ _
    rw [e3]; exact congrArg _ (e6 w).symm
  · refine (smoothConv_iff_pointJetConv.1 (smoothConv_readE D.k_lim hψ'.smoothChart h0)).congr (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [ψ.open_target.mem_nhds h0] with z hz
    rw [readE_of_holChart hψ' hz]
    exact ContinuousLinearMap.ext fun w => by rw [nodeBel_Jc_apply, mulIC_apply]

/-! ## 5. P4 and P5 -/

omit h in
/-- The limits at a point `p` with a coordinate `χ`, in each direction, give the uniform convergence near `p`. -/
theorem eventually_close {S : Type} [TopologicalSpace S] {p : S} {χ : OpenPartialHomeomorph S ℂ} (hp : p ∈ χ.source) (h0 : χ p = 0) {F : ℕ → S → ℝ} {L : S → ℝ} {v : Circle → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ θ, Tendsto (fun q : ℕ × ℂ => F q.1 (χ.symm q.2)) (atTop ×ˢ rayF θ) (𝓝 (v θ))) (hL : ∀ θ, ∀ᶠ w in rayF θ, |L (χ.symm w) - v θ| ≤ ε / 2) :
    ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ≠ p → |F q.1 q.2 - L q.2| ≤ ε := by
  have h1 : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝[≠] (0 : ℂ), |F q.1 (χ.symm q.2) - L (χ.symm q.2)| ≤ ε := eventually_of_rayF fun θ => by
    filter_upwards [Metric.tendsto_nhds.1 (hF θ) (ε / 2) (half_pos hε), tendsto_snd.eventually (hL θ)] with q h2 h3
    rw [Real.dist_eq] at h2
    have h4 := abs_lt.1 h2
    have h5 := abs_le.1 h3
    rw [abs_le]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  have h2 : Tendsto χ (𝓝[≠] p) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (χ.continuousAt hp).tendsto; rw [h0] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (χ.open_source.mem_nhds hp)] with q hq hq' h3
      exact hq (χ.injOn hq' hp (h3.trans h0.symm))
  have h3 : ∀ᶠ q : ℕ × S in atTop ×ˢ 𝓝[≠] p, |F q.1 q.2 - L q.2| ≤ ε := by
    filter_upwards [(tendsto_fst.prodMk (h2.comp tendsto_snd)).eventually h1, tendsto_snd.eventually (nhdsWithin_le_nhds (χ.open_source.mem_nhds hp))] with q h4 h5
    have h6 : χ.symm (χ q.2) = q.2 := χ.left_inv h5
    change |F q.1 (χ.symm (χ q.2)) - L (χ.symm (χ q.2))| ≤ ε at h4
    rwa [h6] at h4
  obtain ⟨A, hA, O, hO, hAO⟩ := eventually_prod_iff.1 h3
  exact eventually_prod_iff.2 ⟨A, hA, fun q => q ≠ p → O q, eventually_nhdsWithin_iff.1 hO, fun h4 _ h5 h6 => hAO h4 (h5 h6)⟩

omit h in
/-- The inverse of a chart leads punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_symm_ne {S : Type} [TopologicalSpace S] {p : S} {χ : OpenPartialHomeomorph S ℂ} (hp : p ∈ χ.source) (h0 : χ p = 0) : Tendsto χ.symm (𝓝[≠] 0) (𝓝[≠] p) := by
  have h1 : (0 : ℂ) ∈ χ.target := h0 ▸ χ.map_source hp
  have h2 : χ.symm 0 = p := by rw [← h0]; exact χ.left_inv hp
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (χ.continuousAt_symm h1).tendsto; rw [h2] at this; exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (χ.open_target.mem_nhds h1)] with w hw hw' h3
    exact hw (by rw [← χ.right_inv hw', h3, h0]; rfl)

omit h in
theorem eventually_notMem_ne {S : Type} [TopologicalSpace S] [T1Space S] {F : Set S} (hF : F.Finite) (p : S) : ∀ᶠ q in 𝓝[≠] p, q ∉ F := by
  have h1 : (F \ {p})ᶜ ∈ 𝓝 p := (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with q h2 h3 h4 using h3 ⟨h4, h2⟩

theorem finite_punct : B.punct.Finite := ((finite_range _).union (finite_nodalPts D.X)).subset (by
  rintro x (h1 | h1)
  · exact h1.elim (fun h2 => Or.inl (h.marked (Or.inr h2))) fun h2 => Or.inr ⟨_, h2.choose_spec.1, Sym2.mem_mk_left _ _⟩
  · exact h1.elim (fun h2 => Or.inl (h.marked (Or.inl (Or.inl h2)))) fun h2 => Or.inr ⟨_, h2.choose_spec.1, Sym2.mem_mk_right _ _⟩)

/-- Near each point the other points are neither nodal points nor punctures. -/
theorem eventually_free (p : D.X.S) : ∀ᶠ q in 𝓝[≠] p, q ∉ nodalPts D.X ∧ q ∉ B.punct :=
by
  have h1 : ∀ᶠ q in 𝓝[≠] p, q ∉ nodalPts D.X := eventually_notMem_ne (finite_nodalPts D.X) p
  have h2 : ∀ᶠ q in 𝓝[≠] p, q ∉ B.punct := eventually_notMem_ne (S := D.X.S) h.finite_punct p
  exact h1.and h2

theorem tendsto_u {q : D.X.S} (hq : q ∉ nodalPts D.X) (hq' : q ∉ B.punct) : Tendsto (fun n => (Bn n).u (D.toY n q)) atTop (𝓝 (B.u q)) :=
  (h.conv_u q hq hq').comp (tendsto_id.prodMk tendsto_const_nhds)

/-- P4 near one point. -/
theorem eventually_u {f : Q → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) (p : D.X.S) :
    ∀ᶠ q : ℕ × D.X.S in atTop ×ˢ 𝓝 p, q.2 ∉ nodalPts D.X → q.2 ∉ B.punct → |f ((Bn q.1).u ((h.one q.1).φ q.2)) - f (B.u q.2)| ≤ ε := by
  by_cases hp : p ∈ nodalPts D.X
  · obtain ⟨x, rfl⟩ : ∃ x : nodalPts D.X, x.1 = p := ⟨⟨p, hp⟩, rfl⟩
    obtain ⟨l, hl⟩ := h.neck x
    have hb : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 ∧ ‖w‖ ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with w h1 h2 using ⟨h1, mem_closedBall_zero_iff.1 h2⟩
    have h1 := eventually_close (p := x.1) (χ := D.𝒟.chart x) (D.𝒟.mem x) (D.𝒟.zero x) (F := fun n q => f ((Bn n).u ((h.one n).φ q))) (L := fun q => f (B.u q)) (v := fun θ => f (l θ)) hε (fun θ => ?_) fun θ => ?_
    · filter_upwards [h1] with q h2 h3 _ using h2 fun h4 => h3 (h4 ▸ x.2)
    · refine (((hf.tendsto _).comp (hl θ)).comp (tendsto_stretch_neckF (D.c_lim x) (δ := fun n => (h.one n).ζ) (h.tendsto_τ x) θ)).congr' ?_
      filter_upwards [tendsto_snd.eventually (rayF_le θ hb)] with q h2
      change f ((Bn q.1).u (D.toY q.1 (D.𝒟.pt x _))) = f ((Bn q.1).u (D.toY q.1 (discMap D.𝒟 _ _ _ (D.𝒟.pt x q.2))))
      rw [discMap_pt h2.2]; rfl
    · have h2 := eventually_neckF (D.c_lim x) (((hf.tendsto _).comp (hl θ)).eventually (Metric.closedBall_mem_nhds _ (half_pos hε)))
      have h3 : Tendsto (D.𝒟.chart x).symm (𝓝[≠] 0) (𝓝[≠] x.1) := tendsto_symm_ne (D.𝒟.mem x) (D.𝒟.zero x)
      refine eventually_lim_close (F := fun n w => f ((Bn n).u (D.toY n (D.𝒟.pt x w)))) h2 ?_
      filter_upwards [rayF_le θ (h3.eventually (h.eventually_free x.1))] with w h4
      exact (hf.tendsto _).comp (h.tendsto_u h4.1 h4.2)
  by_cases hp' : p ∈ B.punct
  · obtain ⟨χ, l, hχ, hl⟩ := h.punct p hp' hp
    have h3 : Tendsto χ.symm (𝓝[≠] 0) (𝓝[≠] p) := tendsto_symm_ne hχ.1 hχ.2.1
    have h1 := eventually_close (p := p) (χ := χ) hχ.1 hχ.2.1 (F := fun n q => f ((Bn n).u (D.toY n q))) (L := fun q => f (B.u q)) (v := fun θ => f (l θ)) hε (fun θ => (hf.tendsto _).comp (hl θ)) fun θ => ?_
    · filter_upwards [h1, h.eventually_φ hp] with q h2 h4 _ h5
      rw [h4]; exact h2 fun h6 => h5 (h6 ▸ hp')
    · have h2 := eventually_neckF (c := fun _ => 0) tendsto_const_nhds (P := fun q => |f ((Bn q.1).u (D.toY q.1 (χ.symm q.2))) - f (l θ)| ≤ ε / 2) (θ := θ) (by
        rw [neckF_zero]; exact ((hf.tendsto _).comp (hl θ)).eventually (Metric.closedBall_mem_nhds _ (half_pos hε)))
      refine eventually_lim_close (F := fun n w => f ((Bn n).u (D.toY n (χ.symm w)))) h2 ?_
      filter_upwards [rayF_le θ (h3.eventually (h.eventually_free p))] with w h4
      exact (hf.tendsto _).comp (h.tendsto_u h4.1 h4.2)
  · have h1 : ∀ᶠ q : ℕ × D.X.S in atTop ×ˢ 𝓝 p, |f ((Bn q.1).u (D.toY q.1 q.2)) - f (B.u p)| ≤ ε / 2 := ((hf.tendsto _).comp (h.conv_u p hp hp')).eventually (Metric.closedBall_mem_nhds _ (half_pos hε))
    obtain ⟨A, hA, O, hO, hAO⟩ := eventually_prod_iff.1 h1
    filter_upwards [h1, h.eventually_φ hp, tendsto_snd.eventually hO] with q h2 h3 h4 h5 h6
    have h7 : |f (B.u q.2) - f (B.u p)| ≤ ε / 2 := le_of_tendsto ((((hf.tendsto _).comp (h.tendsto_u h5 h6)).sub_const _).abs) (hA.mono fun n hn => hAO hn h4)
    have h8 := abs_le.1 h2
    have h9 := abs_le.1 h7
    rw [h3, abs_le]; constructor <;> linarith [h8.1, h8.2, h9.1, h9.2]

/-- **P4**: the maps converge uniformly off the punctures and the nodal points. -/
theorem u_lim (f : Q → ℝ) (hf : Continuous f) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ q ∉ nodalPts D.X, q ∉ B.punct → |f ((Bn n).u ((h.one n).φ q)) - f (B.u q)| ≤ ε := by
  have h1 : ∀ᶠ q : ℕ × D.X.S in atTop ×ˢ 𝓝ˢ univ, q.2 ∉ nodalPts D.X → q.2 ∉ B.punct → |f ((Bn q.1).u ((h.one q.1).φ q.2)) - f (B.u q.2)| ≤ ε :=
    isCompact_univ.mem_prod_nhdsSet_of_forall fun p _ => h.eventually_u hf hε p
  rw [nhdsSet_univ] at h1
  obtain ⟨A, hA, O, hO, hAO⟩ := eventually_prod_iff.1 h1
  filter_upwards [hA] with n hn q using hAO hn (eventually_top.1 hO q)

/-- The floors of `B` are constant on the discs. -/
theorem floor_discMap {n : ℕ} (hs : SmallRadii (h.one n).α (h.one n).ζ) (q : D.X.S) : B.floor (discMap D.𝒟 (h.one n).α (h.one n).τ (h.one n).ζ q) = B.floor q := by
  by_cases h1 : ∃ x, q ∈ D.𝒟.cdisk x 1
  · obtain ⟨x, hx⟩ := h1
    have h2 : IsPreconnected (D.𝒟.cdisk x 1) := isPreconnected_cdisk x
    exact h.floor_const.apply_eq_of_isPreconnected h2 (discMap_mem_cdisk hs hx) hx
  · rw [discMap_of_notMem fun x hx => h1 ⟨x, hx⟩]

theorem floor_eq : ∀ᶠ n in atTop, ∀ q ∉ nodalPts D.X, (Bn n).floor ((h.one n).φ q) = g (B.floor q) := by
  filter_upwards [h.floor, h.small] with n h1 h2 q hq
  rw [← h.floor_discMap h2 q]
  exact h1 _ (GlueOne.discMap_mem_dom h2 hq) (discMap_notMem_nodalPts h2 hq)

/-- **P5.** -/
theorem a_lim (q : D.X.S) (hq : q ∉ nodalPts D.X) (hq' : q ∉ B.punct) : Tendsto (fun p : ℕ × D.X.S => (Bn p.1).a ((h.one p.1).φ p.2) - s (B.floor q) p.1) (atTop ×ˢ 𝓝 q) (𝓝 (B.a q)) :=
  (h.conv_a q hq hq').congr' ((h.eventually_φ hq).mono fun p hp => congrArg (fun y => (Bn p.1).a y - s (B.floor q) p.1) hp.symm)

/-! ## 6. The convergence -/

/-- **The convergence in the sense of the compactness theorem from the plumbing data** (BEHWZ, 4.5, 7.3 and 10.2). -/
def pubLim : PubLim (Zn := fun n => NodedSurface.ofNodal (Y n)) B Bn where
  χ := chartAtNode D.𝒟
  hol := chartAtNode_hol D.𝒟
  r := matchAt r
  r_symm := matchAt_symm h.r_symm
  angle x y hi := by
    obtain ⟨ξ, rfl, rfl⟩ := exists_pair hi.1
    rw [chartAtNode_eq, chartAtNode_eq, matchAt_eq]
    exact h.angle ξ hi
  φ n := (h.one n).φ
  gl n := (h.one n).gl
  Γ n := (h.one n).circAt
  pt n := D.toY n
  map := h.map
  E := ∅
  finite_E := finite_empty
  disjoint_E := empty_disjoint _
  str q hq _ := h.str q hq
  u_lim := h.u_lim
  g := g
  g_zero := h.g_zero
  g_succ := h.g_succ
  g_top := h.g_top
  floor_eq := h.floor_eq
  s := s
  a_lim := h.a_lim

end PlumbConv

end Main

end SFT.Compactness
