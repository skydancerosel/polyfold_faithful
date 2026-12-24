import GWMemoir.General.NeckPullback
import GWMemoir.Embed257Reduce

/-!
# Proposition 2.59: convergence in the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 2.59 and
Remark 2.60 (p. 58).

Let `a_k → 0`, `a'_k` be gluing parameters and `φ_k : Z_{a_k} → Z'_{a'_k}` holomorphic embeddings
which converge near the two boundary circles, `ξ_k → ξ_0` on level `0`, and `η_k` the solution of

  `⊕_{a_k}(η_k) = ⊕'_{a'_k}(ξ_k) ∘ φ_k`,  `⊖_{a_k}(η_k) = 0`.

Then `φ_k` converges in `C^∞_loc`, in finite distance to the left and the right boundary, to
holomorphic embeddings `φ^± ` fixing the nodal points, and `η_k → η_0 = (ξ⁺ ∘ φ⁺, ξ⁻ ∘ φ⁻)` on
level `0`.

**How we read the data.**  As in `GWMemoir.Trans257Data`: `φ_k` is given in the `+` coordinates
(`Fp k`) and in the `-` coordinates (`Fm k`), as lifts to strips of `ℂ`, related by `compat`.
The minus end is read from the right boundary, `z ↦ -Fm(-z)` (`NeckSequence.Fr`).  Convergence
near the boundary circles is `BoundaryConv`: uniform convergence of all derivatives on a boundary
annulus, *to a map which is an immersion up to the boundary circle* and avoids the nodal point.
This last clause has to be part of the assumption: `drifting_translations` gives embeddings
which converge near the boundary, viewed as maps into the disc `D_x'`, in the `C^∞`-sense to the
constant map `x'`, and there is no limit embedding.  For the memoir's use of the proposition, the
maps near the boundary are restrictions of isomorphisms converging to an isomorphism, so that the
clause holds.

`a'_k → 0` is a consequence (`NeckSequence.length_bdd`).

## Main results

* `NeckSequence`: the data; `NeckSequence.length_bdd`: `|R(a_k) - R(a'_k)|` is bounded.
* **`NeckSequence.exists_limit`**: Proposition 2.59, `φ_k → φ^±`, with `φ^±(z) = z + c^± + O(e^{-2π|s|})`.
* **`NeckSequence.converges`**: Proposition 2.59, `η_k → η_0`; the existence of the solutions `η_k`
  for large `k` and of `η_0` is part of the statement.
* **`NeckSequence.proposition_2_59`**: both parts in one statement.
* `drifting_translations`: on the reading of the convergence near the boundary.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Real
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Comp51 (c51_w)
open GWMemoir.Neck GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir.General

/-! ## 1. Preparations -/

lemma tendsto_glLength {a : ℕ → ℂ} (h0 : ∀ k, a k ≠ 0) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun k => glLength (a k)) atTop atTop := by
  have h1 : Tendsto (fun k => ‖a k‖) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using ha.norm, Eventually.of_forall fun k =>
      norm_pos_iff.2 (h0 k)⟩
  have h2 := Real.tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)
  exact tendsto_atTop_add_const_right _ (-Real.exp 1) h2

lemma stepFn_of_isCutoff {β : ℝ → ℝ} (h : IsCutoff β) : StepFn β :=
  ⟨h.smooth, h.mem, h.one_of_le, fun _ hs => h.zero_of_ge hs⟩

lemma c51_w_add_int (p q : ℝ) (m : ℤ) : c51_w (p, q + m) = c51_w (p, q) := by
  simp only [c51_w, GWMemoir.Comp51.rot0_add_int]

lemma shT_c51_w (R ϑ p q : ℝ) : Neck.shT R ϑ (c51_w (p, q)) = c51_w (p - R, q - ϑ) := by
  simp only [Neck.shT, c51_w]
  rw [rot_rot]
  refine Prod.ext rfl ?_
  simp only [rot]
  congr 2
  simp

/-! ## 2. The data -/

/-- **The data of Proposition 2.59** in cylinder coordinates. -/
structure NeckSequence where
  a : ℕ → ℂ
  b : ℕ → ℂ
  a_ne : ∀ k, a k ≠ 0
  b_ne : ∀ k, b k ≠ 0
  a_lt : ∀ k, ‖a k‖ < 1 / 2
  b_lt : ∀ k, ‖b k‖ < 1 / 2
  a_lim : Tendsto a atTop (𝓝 0)
  /-- the embeddings in the `+` and `-` coordinates -/
  Fp : ℕ → ℂ → ℂ
  Fm : ℕ → ℂ → ℂ
  emb_p : ∀ k, NeckEmbedding (glLength (a k)) (Fp k)
  emb_m : ∀ k, NeckEmbedding (glLength (a k)) (sideMap (-1) (Fm k))
  maps_p : ∀ k, MapsTo (Fp k) (neckStrip (glLength (a k))) (neckStrip (glLength (b k)))
  /-- `Fp` and `Fm` are the same map, through `[s', t'] = [s - R, t - ϑ]` -/
  compat : ∀ k, ∀ z ∈ neckStrip (glLength (a k)), ∃ m : ℤ,
    Fm k (z - (glLength (a k) + glTwist (a k) * Complex.I)) =
      Fp k z - (glLength (b k) + glTwist (b k) * Complex.I) + m * Complex.I
  /-- convergence near the two boundary circles -/
  ρ : ℝ
  Gp₀ : ℂ → ℂ
  Gm₀ : ℂ → ℂ
  conv_p : BoundaryConv ρ Fp Gp₀
  conv_m : BoundaryConv ρ (fun k => sideMap (-1) (Fm k)) Gm₀

namespace NeckSequence

variable (N : NeckSequence)

/-- The map read from the right boundary. -/
def Fr (k : ℕ) : ℂ → ℂ := sideMap (-1) (N.Fm k)

lemma tendsto_length : Tendsto (fun k => glLength (N.a k)) atTop atTop :=
  tendsto_glLength N.a_ne N.a_lim

/-- **The lengths of the necks differ by a bounded amount.** -/
theorem length_bdd : ∃ M : ℝ, ∀ᶠ k in atTop, |glLength (N.a k) - glLength (N.b k)| ≤ M := by
  obtain ⟨c, hc, M, S, hM, hS, h1⟩ := neck_uniform_bounds N.tendsto_length N.emb_p N.conv_p
  obtain ⟨c', hc', M', S', hM', hS', h1'⟩ := neck_uniform_bounds N.tendsto_length N.emb_m N.conv_m
  obtain ⟨B, -, h2⟩ := h1 0
  obtain ⟨B', -, h2'⟩ := h1' 0
  refine ⟨M + M', ?_⟩
  filter_upwards [h2, h2', N.tendsto_length.eventually_gt_atTop (2 * S),
    N.tendsto_length.eventually_gt_atTop (2 * S'), N.tendsto_length.eventually_gt_atTop 0]
    with k k1 k2 k3 k4 k5
  set R := glLength (N.a k)
  have hz : (((R / 2 : ℝ) : ℂ)) ∈ neckStrip R := ⟨by simpa using k5, by simp; linarith⟩
  obtain ⟨m, hm⟩ := N.compat k _ hz
  have e1 := (k1 ((R / 2 : ℝ) : ℂ) (by simpa using k5) (by simp; linarith)).2.2
  have e2 := (k2 (-(((R / 2 : ℝ) : ℂ) - (R + glTwist (N.a k) * Complex.I)))
    (by simp; linarith) (by simp; linarith)).2.2
  have e3 : (sideMap (-1) (N.Fm k)
      (-(((R / 2 : ℝ) : ℂ) - (R + glTwist (N.a k) * Complex.I)))).re =
      -((N.Fp k ((R / 2 : ℝ) : ℂ)).re - glLength (N.b k)) := by
    simp only [sideMap]
    rw [show (((-1 : ℝ) : ℂ)) * -(((R / 2 : ℝ) : ℂ) - (R + glTwist (N.a k) * Complex.I)) =
      ((R / 2 : ℝ) : ℂ) - (R + glTwist (N.a k) * Complex.I) by push_cast; ring, hm]
    simp
  rw [e3] at e2
  simp only [Complex.ofReal_re, Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at e1 e2
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

/-- `Z_a → Z'_b` read from the right boundary. -/
lemma maps_m (k : ℕ) : MapsTo (sideMap (-1) (N.Fm k)) (neckStrip (glLength (N.a k)))
    (neckStrip (glLength (N.b k))) := by
  intro z hz
  set τ : ℂ := glLength (N.a k) + glTwist (N.a k) * Complex.I with hτ
  have hz' : τ - z ∈ neckStrip (glLength (N.a k)) :=
    ⟨by simp [hτ]; linarith [hz.2], by simp [hτ]; exact hz.1⟩
  obtain ⟨m, hm⟩ := N.compat k _ hz'
  have h1 := N.maps_p k hz'
  have e : (sideMap (-1) (N.Fm k) z).re = glLength (N.b k) - (N.Fp k (τ - z)).re := by
    have e1 : ((-1 : ℝ) : ℂ) * z = τ - z - τ := by push_cast; ring
    rw [sideMap, e1, hm]; simp
  exact ⟨by rw [e]; linarith [h1.2], by rw [e]; linarith [h1.1]⟩

/-- The limit of embeddings of necks into necks maps the half-plane to itself. -/
lemma mapsTo_halfPlane_of_limit {R R' : ℕ → ℝ} (hR : Tendsto R atTop atTop) {F : ℕ → ℂ → ℂ}
    (hF : ∀ k, MapsTo (F k) (neckStrip (R k)) (neckStrip (R' k))) {G : ℂ → ℂ}
    (hG : HalfEmbedding G) (hc : ∀ (S : ℝ) (j : ℕ),
      TendstoUniformlyOn (fun k => deriv^[j] (F k)) (deriv^[j] G) atTop (neckStrip S)) :
    MapsTo G halfPlane halfPlane := by
  have h0 : ∀ z ∈ halfPlane, 0 ≤ (G z).re := fun z hz => by
    have h1 : Tendsto (fun k => F k z) atTop (𝓝 (G z)) :=
      (hc (z.re + 1) 0).tendsto_at ⟨hz, by linarith⟩
    refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp h1) ?_
    filter_upwards [hR.eventually_gt_atTop z.re] with k hk
    exact (hF k ⟨hz, hk⟩).1.le
  intro z hz
  refine lt_of_le_of_ne (h0 z hz) fun h => ?_
  have hd := (hG.holo.analyticOnNhd isOpen_halfPlane z hz).hasStrictDerivAt
  have hop := hd.map_nhds_eq (hG.deriv_ne_zero hz)
  have h2 : G '' halfPlane ∈ 𝓝 (G z) := by
    rw [← hop]; exact image_mem_map (isOpen_halfPlane.mem_nhds hz)
  obtain ⟨r, hr0, hrs⟩ := Metric.mem_nhds_iff.1 h2
  obtain ⟨w, hw, hwe⟩ := hrs (show G z - (r / 2 : ℝ) ∈ Metric.ball (G z) r by
    rw [mem_ball_iff_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith)
  have h3 := h0 w hw
  rw [hwe] at h3
  simp only [Complex.sub_re, Complex.ofReal_re] at h3
  linarith

/-- **The first half of Proposition 2.59**: `φ_k → φ^±` in `C^∞` in finite distance to the two
boundary circles; `φ^±` are holomorphic embeddings, equal to a translation-rotation up to
`O(e^{-2π|s|})`, so that `φ⁺(x) = x'`, `φ⁻(y) = y'`. -/
theorem exists_limit : ∃ Gp Gm : ℂ → ℂ, HalfEmbedding Gp ∧ HalfEmbedding (sideMap (-1) Gm) ∧
    (∀ (S : ℝ) (j : ℕ), TendstoUniformlyOn (fun k => deriv^[j] (N.Fp k)) (deriv^[j] Gp) atTop
      (neckStrip S)) ∧
    (∀ (S : ℝ) (j : ℕ), TendstoUniformlyOn (fun k => deriv^[j] (sideMap (-1) (N.Fm k)))
      (deriv^[j] (sideMap (-1) Gm)) atTop (neckStrip S)) ∧
    MapsTo Gp halfPlane halfPlane ∧ MapsTo (sideMap (-1) Gm) halfPlane halfPlane ∧
    (∃ c : ℂ, ∀ (j : ℕ) (z : ℂ), 1 ≤ z.re →
      ‖deriv^[j] (fun z => Gp z - z - c) z‖ ≤ neckConst j * Real.exp (-(2 * π * z.re))) ∧
    (∃ c : ℂ, ∀ (j : ℕ) (z : ℂ), 1 ≤ z.re →
      ‖deriv^[j] (fun z => sideMap (-1) Gm z - z - c) z‖ ≤
        neckConst j * Real.exp (-(2 * π * z.re))) := by
  obtain ⟨Gp, hGp, -, hp⟩ := exists_neck_limit N.tendsto_length N.emb_p N.conv_p
  obtain ⟨Gr, hGr, -, hr⟩ := exists_neck_limit N.tendsto_length N.emb_m N.conv_m
  have e : sideMap (-1) (sideMap (-1) Gr) = Gr := by funext z; simp [sideMap]
  refine ⟨Gp, sideMap (-1) Gr, hGp, by rwa [e], hp, by rwa [e], ?_, ?_,
    exists_neck_limit_decay N.tendsto_length N.emb_p hGp hp, ?_⟩
  · exact mapsTo_halfPlane_of_limit N.tendsto_length N.maps_p hGp hp
  · rw [e]; exact mapsTo_halfPlane_of_limit N.tendsto_length N.maps_m hGr hr
  · rw [e]; exact exists_neck_limit_decay N.tendsto_length N.emb_m hGr hr

/-! ## 3. The solutions of the gluing equations -/

section Solutions

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "Ep" => scPair δ h0 hmono
local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

variable {β β' : ℝ → ℝ} (hβ : IsCutoff β) (hβ' : IsCutoff β')

variable {δ h0 hmono}

/-- The quotient maps have bounded right inverses: a convergent sequence of classes lifts to a
convergent sequence. -/
lemma exists_lift_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) {x : ℕ → E ⧸ S} {x₀ : E ⧸ S} (hx : Tendsto x atTop (𝓝 x₀)) :
    ∃ (y : ℕ → E) (y₀ : E), (∀ k, S.mkQ (y k) = x k) ∧ S.mkQ y₀ = x₀ ∧
      Tendsto y atTop (𝓝 y₀) := by
  obtain ⟨y₀, hy₀⟩ := Submodule.mkQ_surjective S x₀
  have h1 : ∀ k, ∃ d : E, S.mkQ d = x k - x₀ ∧ ‖d‖ < ‖x k - x₀‖ + 1 / ((k : ℝ) + 1) := fun k =>
    Submodule.Quotient.norm_mk_lt (x k - x₀) (by positivity)
  choose d hd1 hd2 using h1
  refine ⟨fun k => y₀ + d k, y₀, fun k => by rw [map_add, hy₀, hd1]; abel, hy₀, ?_⟩
  have h2 : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => (hd2 k).le) ?_
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hx).add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  simpa using tendsto_const_nhds.add h2

/-- A choice of elements approaching a limit. -/
lemma exists_seq_tendsto {E : Type*} [NormedAddCommGroup E] {P : ℕ → E → Prop} {v : E}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∃ u, P j u ∧ ‖u - v‖ ≤ ε) :
    ∃ w : ℕ → E, Tendsto w atTop (𝓝 v) ∧ ∀ᶠ j in atTop, P j (w j) := by
  classical
  have h1 : ∀ j, ∃ w, (∃ u, P j u) → P j w ∧ ∀ u, P j u → ‖w - v‖ ≤ ‖u - v‖ + 1 / ((j : ℝ) + 1) := by
    intro j
    by_cases hj : ∃ u, P j u
    · have hne : ((fun u => ‖u - v‖) '' {u | P j u}).Nonempty :=
        Set.Nonempty.image _ hj
      obtain ⟨-, ⟨w, hw, rfl⟩, hwl⟩ := exists_lt_of_csInf_lt hne
        (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1)))
      have hbd : BddBelow ((fun u => ‖u - v‖) '' {u | P j u}) :=
        ⟨0, by rintro - ⟨u, -, rfl⟩; exact norm_nonneg _⟩
      refine ⟨w, fun _ => ⟨hw, fun u hu => ?_⟩⟩
      have h1 := csInf_le hbd (mem_image_of_mem _ hu)
      simp only at hwl h1
      linarith
    · exact ⟨v, fun h => absurd h hj⟩
  choose w hw using h1
  refine ⟨w, ?_, (h 1 one_pos).mono fun j ⟨u, hu, _⟩ => (hw j ⟨u, hu⟩).1⟩
  rw [Metric.tendsto_atTop']
  intro ε hε
  have h2 : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < ε / 2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity)
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((h (ε / 2) (by positivity)).and h2)
  refine ⟨n, fun j hj => ?_⟩
  obtain ⟨⟨u, hu, hul⟩, h3⟩ := hn j hj.le
  rw [dist_eq_norm]
  linarith [(hw j ⟨u, hu⟩).2 u hu]

/-- `⊕'_b(ξ)` on representatives. -/
lemma glued_ae {b : ℂ} (hb : b ≠ 0) (hb2 : ‖b‖ < 1 / 2) {ξ : Ep 0} {u v U : H (3 + 0) (hdm 0)}
    (hu : qP δ h0 hmono 0 u = ξ.2.1) (hv : qN δ h0 hmono 0 v = ξ.2.2)
    (hU : qZ δ h0 hmono (R := glLength b) 0 U =
      (Phi δ h0 hmono hβ' (two_le_glLength hb hb2) (glTwist b) 0 ξ).1) :
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength b) → (vl U) y = ξ.1 + β' (y.1 - glLength b / 2) * (vl u) y +
      (1 - β' (y.1 - glLength b / 2)) * (vl v) (Neck.shT (glLength b) (glTwist b) y) := by
  have hξ : ξ = (ξ.1, qP δ h0 hmono 0 u, qN δ h0 hmono 0 v) :=
    Prod.ext rfl (Prod.ext hu.symm hv.symm)
  rw [hξ] at hU
  have hU2 := hU.trans (tr257_phi_fst (δ := δ) (h0 := h0) (hmono := hmono) hβ'
    (two_le_glLength hb hb2) (glTwist b) ξ.1 u v)
  filter_upwards [tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono)
    (I := Ioo 0 (glLength b)) (hI := measurableSet_Ioo) (m := 0) hU2,
    tr257_val_glue (δ := δ) (h0 := h0) (hmono := hmono) hβ' (glLength b) (glLength b)
      (glTwist b) ξ.1 u v] with y h1 h2 hy
  rw [h1 hy, h2, chiZ_one ⟨hy.1.le, hy.2.le⟩, mul_one]
  rfl

lemma tr257_cylMap_eq (F : ℂ → ℂ) (x : ℝ × ℝ) :
    tr257_cylMap F x = c51_w ((F (toC x)).re, (F (toC x)).im) := rfl

/-- **The `+` pull-backs** `ζ_k⁺` and their limit. -/
theorem exists_pull_pos {Gp : ℂ → ℂ} (hGp : HalfEmbedding Gp)
    (hp : ∀ (S : ℝ) (j : ℕ), TendstoUniformlyOn (fun k => deriv^[j] (N.Fp k)) (deriv^[j] Gp) atTop
      (neckStrip S)) (hGpm : MapsTo Gp halfPlane halfPlane)
    {ξ : ℕ → Ep 0} {ξ₀ : Ep 0} {u v : ℕ → H (3 + 0) (hdm 0)} {u₀ v₀ : H (3 + 0) (hdm 0)}
    (hu : ∀ k, qP δ h0 hmono 0 (u k) = (ξ k).2.1) (hu₀ : qP δ h0 hmono 0 u₀ = ξ₀.2.1)
    (hv : ∀ k, qN δ h0 hmono 0 (v k) = (ξ k).2.2)
    (hul : Tendsto u atTop (𝓝 u₀)) (hvl : Tendsto v atTop (𝓝 v₀)) :
    ∃ (ζ : ℕ → (scHalfPos δ h0 hmono) 0) (ζ₀ : (scHalfPos δ h0 hmono) 0),
      Tendsto ζ atTop (𝓝 ζ₀) ∧
      em257_PullCondP δ h0 hmono hβ' 0 0 (tr257_cylMap Gp) ξ₀ ζ₀ ∧
      ∀ᶠ k in atTop, em257_PullCondP δ h0 hmono hβ' (N.a k) (N.b k) (tr257_cylMap (N.Fp k))
        (ξ k) (ζ k) := by
  obtain ⟨M', hM'⟩ := N.length_bdd
  have e1 : ∀ F : ℂ → ℂ, sideMap 1 F = F := fun F => by funext z; simp [sideMap]
  obtain ⟨w₀, hw₀, hP₀, hPk, hε⟩ := neck_pullback_tendsto (σ := 1) (Or.inl rfl) (3 + 0) (hdm 0)
    (stepFn_of_isCutoff hβ') N.tendsto_length hM' N.emb_p N.conv_p hGp hp
    (τ := fun k => glLength (N.b k) + glTwist (N.b k) * Complex.I) (fun k => by simp) hul hvl
  obtain ⟨w, hwl, hwP⟩ := exists_seq_tendsto hε
  refine ⟨fun k => qP δ h0 hmono 0 (w k), qP δ h0 hmono 0 w₀,
    ((qP δ h0 hmono 0).continuous.tendsto _).comp hwl, ?_, ?_⟩
  · unfold em257_PullCondP
    rw [if_pos rfl]
    intro u' w' hu' hw'
    filter_upwards [hw₀, hP₀ _ (tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono)
      (I := Ioi 0) (hI := measurableSet_Ioi) (m := 0) (hu'.trans hu₀.symm)),
      tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono)
        (I := Ioi 0) (hI := measurableSet_Ioi) (m := 0) hw'] with x x1 x2 x3 hx
    rw [e1] at x1 x2
    rw [x3 hx, x1 (by linarith), tr257_cylMap_eq]
    refine (x2 (by linarith) ?_).symm
    exact hGpm (show 0 < (toC x).re by rw [toC_re]; exact hx)
  · filter_upwards [hwP, hPk, N.tendsto_length.eventually_gt_atTop 4] with k k1 k2 k3
    unfold em257_PullCondP
    rw [if_neg (N.a_ne k), dif_pos ⟨N.a_lt k, N.b_ne k, N.b_lt k⟩]
    intro U w' hU hw'
    filter_upwards [k1, k2 _ (glued_ae hβ' (N.b_ne k) (N.b_lt k) (hu k) (hv k) hU),
      tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono)
        (I := Ioi 0) (hI := measurableSet_Ioi) (m := 0) hw'] with x x1 x2 x3 hx
    rw [e1] at x1 x2
    have hz : N.Fp k (toC x) ∈ neckStrip (glLength (N.b k)) :=
      N.maps_p k ⟨by rw [toC_re]; exact hx.1, by rw [toC_re]; linarith [hx.2]⟩
    rw [x3 hx.1, x1 (by linarith [hx.1]) (by linarith [hx.2]), tr257_cylMap_eq,
      x2 (by linarith [hx.1]) (by linarith [hx.2]) hz, shT_c51_w]
    simp only [one_mul, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_add, c51_w]
    ring

/-- **The `-` pull-backs** `ζ_k⁻` and their limit. -/
theorem exists_pull_neg {Gp Gm : ℂ → ℂ} (hGm : HalfEmbedding (sideMap (-1) Gm))
    (hm : ∀ (S : ℝ) (j : ℕ), TendstoUniformlyOn (fun k => deriv^[j] (sideMap (-1) (N.Fm k)))
      (deriv^[j] (sideMap (-1) Gm)) atTop (neckStrip S))
    (hGmm : MapsTo (sideMap (-1) Gm) halfPlane halfPlane)
    {ξ : ℕ → Ep 0} {ξ₀ : Ep 0} {u v : ℕ → H (3 + 0) (hdm 0)} {u₀ v₀ : H (3 + 0) (hdm 0)}
    (hu : ∀ k, qP δ h0 hmono 0 (u k) = (ξ k).2.1)
    (hv : ∀ k, qN δ h0 hmono 0 (v k) = (ξ k).2.2) (hv₀ : qN δ h0 hmono 0 v₀ = ξ₀.2.2)
    (hul : Tendsto u atTop (𝓝 u₀)) (hvl : Tendsto v atTop (𝓝 v₀)) :
    ∃ (ζ : ℕ → (scHalfNeg δ h0 hmono) 0) (ζ₀ : (scHalfNeg δ h0 hmono) 0),
      Tendsto ζ atTop (𝓝 ζ₀) ∧
      em257_PullCondM δ h0 hmono hβ' 0 0 (tr257_cylMap Gp) (tr257_cylMap Gm) ξ₀ ζ₀ ∧
      ∀ᶠ k in atTop, em257_PullCondM δ h0 hmono hβ' (N.a k) (N.b k) (tr257_cylMap (N.Fp k))
        (tr257_cylMap (N.Fm k)) (ξ k) (ζ k) := by
  obtain ⟨M', hM'⟩ := N.length_bdd
  have e1 : ∀ F : ℂ → ℂ, sideMap (-1) (sideMap (-1) F) = F := fun F => by
    funext z; simp [sideMap]
  obtain ⟨w₀, hw₀, hP₀, hPk, hε⟩ := neck_pullback_tendsto (σ := -1) (Or.inr rfl) (3 + 0) (hdm 0)
    (stepFn_of_isCutoff hβ') N.tendsto_length hM' N.emb_m N.conv_m hGm hm
    (τ := fun k => glLength (N.b k) + glTwist (N.b k) * Complex.I) (fun k => by simp) hvl hul
  obtain ⟨w, hwl, hwP⟩ := exists_seq_tendsto hε
  refine ⟨fun k => qN δ h0 hmono 0 (w k), qN δ h0 hmono 0 w₀,
    ((qN δ h0 hmono 0).continuous.tendsto _).comp hwl, ?_, ?_⟩
  · unfold em257_PullCondM
    rw [if_pos rfl]
    intro v' w' hv' hw'
    filter_upwards [hw₀, hP₀ _ (tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono)
      (I := Iio 0) (hI := measurableSet_Iio) (m := 0) (hv'.trans hv₀.symm)),
      tr257_ae_of_mk_eq (δ := δ) (h0 := h0) (hmono := hmono)
        (I := Iio 0) (hI := measurableSet_Iio) (m := 0) hw'] with x x1 x2 x3 hx
    rw [e1] at x1 x2
    rw [x3 hx, x1 (by linarith), tr257_cylMap_eq]
    refine (x2 (by linarith) ?_).symm
    have h1 : 0 < (sideMap (-1) Gm (-toC x)).re :=
      hGmm (show 0 < (-toC x).re by rw [Complex.neg_re, toC_re]; linarith)
    simp only [sideMap, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, neg_neg,
      Complex.neg_re] at h1
    change (Gm (toC x)).re < 0
    linarith
  · filter_upwards [hwP, hPk, N.tendsto_length.eventually_gt_atTop 4] with k k1 k2 k3
    unfold em257_PullCondM
    rw [if_neg (N.a_ne k), dif_pos ⟨N.a_lt k, N.b_ne k, N.b_lt k⟩]
    intro U w' hU hw'
    set R := glLength (N.a k) with hR
    set R' := glLength (N.b k) with hR'
    set ϑ := glTwist (N.a k) with hϑ
    set ϑ' := glTwist (N.b k) with hϑ'
    have hq := (measurePreserving_shT R ϑ).quasiMeasurePreserving
    have hq' := (measurePreserving_shT (-R') (-ϑ')).quasiMeasurePreserving
    have k4 := k2 _ (hq'.ae (glued_ae hβ' (N.b_ne k) (N.b_lt k) (hu k) (hv k) hU))
    filter_upwards [hq.ae k1, hq.ae k4, hq.ae (tr257_ae_of_mk_eq (δ := δ) (h0 := h0)
      (hmono := hmono) (I := Iio 0) (hI := measurableSet_Iio) (m := 0) hw')] with x x1 x2 x3 hx
    rw [e1] at x1 x2
    have hy1 : (Neck.shT R ϑ x).1 = x.1 - R := rfl
    obtain ⟨m, hm⟩ := rot_int ϑ x.2
    have hzx : toC x ∈ neckStrip R := ⟨by rw [toC_re]; linarith [hx.1], by rw [toC_re]; exact hx.2⟩
    have hyC : toC (Neck.shT R ϑ x) = toC x - (R + ϑ * Complex.I) + m * Complex.I := by
      simp only [toC, Neck.shT, hm]; push_cast; ring
    obtain ⟨m', hm'⟩ := N.compat k _ hzx
    -- the value of `Fm` at the shifted point
    have hFm : N.Fm k (toC (Neck.shT R ϑ x)) =
        N.Fp k (toC x) - (R' + ϑ' * Complex.I) + ((m' + m : ℤ) : ℂ) * Complex.I := by
      have hper : ∀ (n : ℤ) (z : ℂ), -z ∈ neckStrip R →
          N.Fm k (z + n * Complex.I) = N.Fm k z + n * Complex.I := by
        have h1 : ∀ z : ℂ, -z ∈ neckStrip R → N.Fm k (z + Complex.I) = N.Fm k z + Complex.I := by
          intro z hz
          have h2 := (N.emb_m k).per (-(z + Complex.I)) (by simpa [neckStrip] using hz)
          simp only [sideMap, Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, neg_neg,
            neg_add_rev, neg_add_cancel_comm_assoc] at h2
          linear_combination h2
        have h2 : ∀ (n : ℕ) (z : ℂ), -z ∈ neckStrip R →
            N.Fm k (z + n * Complex.I) = N.Fm k z + n * Complex.I := by
          intro n
          induction n with
          | zero => intro z _; simp
          | succ n ih =>
            intro z hz
            have h3 := h1 (z + n * Complex.I) (by simpa [neckStrip] using hz)
            rw [ih z hz] at h3
            rw [show z + ((n + 1 : ℕ) : ℂ) * Complex.I = z + n * Complex.I + Complex.I by
              push_cast; ring, h3]
            push_cast; ring
        intro n z hz
        rcases Int.eq_nat_or_neg n with ⟨l, rfl | rfl⟩
        · exact_mod_cast h2 l z hz
        · have h3 := h2 l (z - l * Complex.I) (by simpa [neckStrip] using hz)
          rw [sub_add_cancel] at h3
          rw [show z + ((-(l : ℤ) : ℤ) : ℂ) * Complex.I = z - l * Complex.I by push_cast; ring, h3]
          push_cast; ring
      rw [hyC, hper m _ (by
        constructor
        · simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re, toC_re]
          simp; linarith [hx.2]
        · simp only [Complex.neg_re, Complex.sub_re, Complex.add_re, Complex.mul_re, toC_re]
          simp; linarith [hx.1]), hm']
      push_cast; ring
    have hz := N.maps_p k hzx
    have hre : (N.Fm k (toC (Neck.shT R ϑ x))).re = (N.Fp k (toC x)).re - R' := by
      rw [hFm]; simp
    have him : (N.Fm k (toC (Neck.shT R ϑ x))).im =
        (N.Fp k (toC x)).im - ϑ' + ((m' + m : ℤ) : ℝ) := by
      rw [hFm]; simp
    have hback : Neck.shT (-R') (-ϑ') (c51_w ((N.Fm k (toC (Neck.shT R ϑ x))).re,
        (N.Fm k (toC (Neck.shT R ϑ x))).im)) = c51_w ((N.Fp k (toC x)).re, (N.Fp k (toC x)).im) := by
      rw [shT_c51_w, hre, him,
        ← c51_w_add_int (N.Fp k (toC x)).re (N.Fp k (toC x)).im (m' + m)]
      congr 2
      · ring
      · push_cast; ring
    have hσ1 : 0 < -1 * (Neck.shT R ϑ x).1 := by rw [hy1]; linarith [hx.2]
    have hσ2 : -1 * (Neck.shT R ϑ x).1 < R / 2 + 1 := by rw [hy1]; linarith [hx.1]
    have x4 := x2 hσ1 hσ2
    rw [hback] at x4
    have hfwd : Neck.shT R' ϑ' (c51_w ((N.Fp k (toC x)).re, (N.Fp k (toC x)).im)) =
        c51_w ((N.Fm k (toC (Neck.shT R ϑ x))).re, (N.Fm k (toC (Neck.shT R ϑ x))).im) := by
      rw [shT_c51_w, hre, him, c51_w_add_int]
    rw [x3 (show (Neck.shT R ϑ x).1 < 0 by rw [hy1]; linarith [hx.2]), x1 hσ1 hσ2,
      tr257_cylMap_eq, x4 hz, hfwd]
    have hK : β' (-1 * (N.Fm k (toC (Neck.shT R ϑ x))).re - R' / 2) =
        1 - β' ((N.Fp k (toC x)).re - R' / 2) := by
      have := hβ'.symm ((N.Fp k (toC x)).re - R' / 2)
      rw [hre, show -1 * ((N.Fp k (toC x)).re - R') - R' / 2 = -((N.Fp k (toC x)).re - R' / 2) by
        ring]
      linarith
    have hc : c51_w ((N.Fm k (toC (Neck.shT R ϑ x))).re - -1 * (R' + ϑ' * Complex.I).re,
        (N.Fm k (toC (Neck.shT R ϑ x))).im - -1 * (R' + ϑ' * Complex.I).im) =
        c51_w ((N.Fp k (toC x)).re, (N.Fp k (toC x)).im) := by
      rw [← hback, shT_c51_w]
      congr 2 <;> simp
    rw [hK, hc]
    simp only [c51_w]
    ring

/-- **Proposition 2.59.**  Let `ξ_k → ξ_0` on level `0`.  For large `k` the equations
`⊕_{a_k}(η_k) = ⊕'_{a'_k}(ξ_k) ∘ φ_k`, `⊖_{a_k}(η_k) = 0` have a (unique) solution `η_k`, the
limit equations `η_0 = (ξ⁺ ∘ φ⁺, ξ⁻ ∘ φ⁻)` have a (unique) solution `η_0`, and `η_k → η_0` on level
`0`; here `φ_k → φ^±` as in `exists_limit`. -/
theorem converges (hδ : 0 < δ 0) {Gp Gm : ℂ → ℂ} (hGp : HalfEmbedding Gp)
    (hGm : HalfEmbedding (sideMap (-1) Gm))
    (hp : ∀ (S : ℝ) (j : ℕ), TendstoUniformlyOn (fun k => deriv^[j] (N.Fp k)) (deriv^[j] Gp) atTop
      (neckStrip S))
    (hm : ∀ (S : ℝ) (j : ℕ), TendstoUniformlyOn (fun k => deriv^[j] (sideMap (-1) (N.Fm k)))
      (deriv^[j] (sideMap (-1) Gm)) atTop (neckStrip S))
    (hGpm : MapsTo Gp halfPlane halfPlane) (hGmm : MapsTo (sideMap (-1) Gm) halfPlane halfPlane)
    {ξ : ℕ → Ep 0} {ξ₀ : Ep 0} (hξ : Tendsto ξ atTop (𝓝 ξ₀)) :
    ∃ (η : ℕ → Ep 0) (η₀ : Ep 0),
      (∀ᶠ k in atTop, tr257_Solves δ h0 hmono hβ hβ' (N.a k) (N.b k) (tr257_cylMap (N.Fp k))
        (tr257_cylMap (N.Fm k)) (ξ k) (η k)) ∧
      tr257_Solves δ h0 hmono hβ hβ' 0 0 (tr257_cylMap Gp) (tr257_cylMap Gm) ξ₀ η₀ ∧
      Tendsto η atTop (𝓝 η₀) := by
  obtain ⟨u, u₀, hu, hu₀, hul⟩ := exists_lift_tendsto _
    (((continuous_fst.comp continuous_snd).tendsto ξ₀).comp hξ)
  obtain ⟨v, v₀, hv, hv₀, hvl⟩ := exists_lift_tendsto _
    (((continuous_snd.comp continuous_snd).tendsto ξ₀).comp hξ)
  obtain ⟨ζp, ζp₀, h1, h2, h3⟩ := N.exists_pull_pos hβ' hGp hp hGpm hu hu₀ hv hul hvl
  obtain ⟨ζm, ζm₀, h4, h5, h6⟩ := N.exists_pull_neg (Gp := Gp) hβ' hGm hm hGmm hu hv hv₀ hul hvl
  refine ⟨fun k => piSc δ h0 hmono hβ (N.a k, ((ξ k).1, ζp k, ζm k)),
    piSc δ h0 hmono hβ (0, (ξ₀.1, ζp₀, ζm₀)), ?_,
    em257_solves_pi hβ hβ' (by simp) (fun h => absurd rfl h) h2 h5, ?_⟩
  · filter_upwards [h3, h6] with k k1 k2
    exact em257_solves_pi hβ hβ' (N.a_lt k) (fun _ => ⟨N.b_ne k, N.b_lt k⟩) k1 k2
  · have hc := (memoir_theorem_2_49_two δ h0 hmono hβ hδ 0).isSc0.continuousOn_base
    have h7 : Tendsto (fun k => ((N.a k, ((ξ k).1, ζp k, ζm k)) :
        ((ScBanach.const ℂ).prod Ep) 0)) atTop (𝓝 (0, (ξ₀.1, ζp₀, ζm₀))) :=
      N.a_lim.prodMk_nhds (((continuous_fst.tendsto ξ₀).comp hξ).prodMk_nhds (h1.prodMk_nhds h4))
    refine (hc.continuousAt ?_).tendsto.comp h7
    have ho : IsOpen {p : ℂ × (Ep 0) | ‖p.1‖ < 1 / 2} :=
      isOpen_lt continuous_fst.norm continuous_const
    exact ho.mem_nhds (by simp)

variable (δ h0 hmono) in
/-- **Proposition 2.59**, in one statement: `φ_k` converges in `C^∞` in finite distance to the two
boundary circles to holomorphic embeddings `φ^±` fixing the nodal points, and whenever `ξ_k → ξ_0`
on level `0`, the solutions `η_k` converge on level `0` to the solution `η_0` of
`η^± = ξ^± ∘ φ^±`. -/
theorem proposition_2_59 (hδ : 0 < δ 0) : ∃ Gp Gm : ℂ → ℂ,
    HalfEmbedding Gp ∧ HalfEmbedding (sideMap (-1) Gm) ∧
    (∀ (S : ℝ) (j : ℕ), TendstoUniformlyOn (fun k => deriv^[j] (N.Fp k)) (deriv^[j] Gp) atTop
      (neckStrip S)) ∧
    (∀ (S : ℝ) (j : ℕ), TendstoUniformlyOn (fun k => deriv^[j] (sideMap (-1) (N.Fm k)))
      (deriv^[j] (sideMap (-1) Gm)) atTop (neckStrip S)) ∧
    ∀ (ξ : ℕ → Ep 0) (ξ₀ : Ep 0), Tendsto ξ atTop (𝓝 ξ₀) →
      (∀ᶠ k in atTop, tr257_Solves δ h0 hmono hβ hβ' (N.a k) (N.b k) (tr257_cylMap (N.Fp k))
        (tr257_cylMap (N.Fm k)) (ξ k) (tr257_sol δ h0 hmono hβ hβ' (N.a k) (N.b k)
          (tr257_cylMap (N.Fp k)) (tr257_cylMap (N.Fm k)) (ξ k))) ∧
      tr257_Solves δ h0 hmono hβ hβ' 0 0 (tr257_cylMap Gp) (tr257_cylMap Gm) ξ₀
        (tr257_sol δ h0 hmono hβ hβ' 0 0 (tr257_cylMap Gp) (tr257_cylMap Gm) ξ₀) ∧
      Tendsto (fun k => tr257_sol δ h0 hmono hβ hβ' (N.a k) (N.b k) (tr257_cylMap (N.Fp k))
        (tr257_cylMap (N.Fm k)) (ξ k)) atTop
        (𝓝 (tr257_sol δ h0 hmono hβ hβ' 0 0 (tr257_cylMap Gp) (tr257_cylMap Gm) ξ₀)) := by
  obtain ⟨Gp, Gm, h1, h2, h3, h4, h5, h6, -, -⟩ := N.exists_limit
  refine ⟨Gp, Gm, h1, h2, h3, h4, fun ξ ξ₀ hξ => ?_⟩
  obtain ⟨η, η₀, k1, k2, k3⟩ := N.converges hβ hβ' hδ h1 h2 h3 h4 h5 h6 hξ
  refine ⟨?_, by rw [tr257_sol_eq k2]; exact k2, ?_⟩
  · filter_upwards [k1] with k hk
    rw [tr257_sol_eq hk]; exact hk
  · rw [tr257_sol_eq k2]
    exact k3.congr' (k1.mono fun k hk => (tr257_sol_eq hk).symm)

end Solutions

end NeckSequence

/-! ## 4. The clause on the limit near the boundary -/

/-- **The reading of the convergence near the boundary.**  The translations `z ↦ z + k` are
embeddings of the necks `{0 < Re z < R}` into `{0 < Re z < R + 2k}`, symmetric in the two ends.  In the
coordinate `w = e^{-2π z}` of the discs `D_x`, `D_x'` they are the maps `w ↦ e^{-2π k} w`, which
converge with all derivatives, uniformly on the whole disc, to the constant map with value the
nodal point `0`; in the cylinder coordinates they have no limit at any point.  So convergence near
the boundary "as maps into the discs" gives a limit embedding only if the limit near the boundary is
itself an embedding. -/
theorem drifting_translations (R : ℝ) :
    (∀ k : ℕ, NeckEmbedding R fun z => z + k) ∧
    (∀ k : ℕ, MapsTo (fun z : ℂ => z + k) (neckStrip R) (neckStrip (R + 2 * k))) ∧
    (∀ k : ℕ, ∀ z : ℂ, Complex.exp (-(2 * π * (z + k))) =
      Real.exp (-(2 * π * k)) * Complex.exp (-(2 * π * z))) ∧
    (∀ j : ℕ, TendstoUniformlyOn
      (fun (k : ℕ) => deriv^[j] fun w : ℂ => (Real.exp (-(2 * π * k)) : ℂ) * w) (fun _ => 0) atTop
      (Metric.closedBall 0 1)) ∧
    ∀ z : ℂ, ¬ ∃ w, Tendsto (fun k : ℕ => z + (k : ℂ)) atTop (𝓝 w) := by
  refine ⟨fun k => ⟨?_, fun z _ => by ring, ?_⟩, fun k z hz => ?_, fun k z => ?_, fun j => ?_,
    fun z ⟨w, hw⟩ => ?_⟩
  · exact (differentiable_id.add_const _).differentiableOn
  · intro x _ y _ m h
    exact ⟨m, by linear_combination h⟩
  · have h1 := hz.1
    have h2 := hz.2
    have h3 : (0 : ℝ) ≤ k := k.cast_nonneg
    exact ⟨by simp; linarith, by simp; linarith⟩
  · rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  · have hd : ∀ (j : ℕ) (c w : ℂ), ‖w‖ ≤ 1 → ‖deriv^[j] (fun w : ℂ => c * w) w‖ ≤ ‖c‖ := by
      intro j c w hw
      rcases j with - | j
      · simp only [Function.iterate_zero, id, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hw
      · have e : deriv (fun w : ℂ => c * w) = fun _ => c := by
          funext w; simpa using ((hasDerivAt_id w).const_mul c).deriv
        rw [Function.iterate_succ_apply, e]
        rcases j with - | j
        · simp
        · have e' : ∀ i : ℕ, deriv^[i] (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 := fun i => by
            induction i with
            | zero => rfl
            | succ i ih => rw [Function.iterate_succ_apply', ih]; simp
          rw [Function.iterate_succ_apply, deriv_const', e']; simp
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h1 : Tendsto (fun k : ℕ => Real.exp (-(2 * π * k))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))
    filter_upwards [h1.eventually_lt_const hε] with k hk w hw
    rw [dist_zero_left]
    refine (hd j _ w (by simpa using hw)).trans_lt ?_
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · have h1 := ((Complex.continuous_re.tendsto w).comp hw)
    have h2 : Tendsto (fun k : ℕ => z.re + (k : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact not_tendsto_nhds_of_tendsto_atTop h2 w.re (by simpa [Function.comp_def] using h1)

end GWMemoir.General
