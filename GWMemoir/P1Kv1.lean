import GWMemoir.P1Kj20

/-!
# Local additions of `S²` which are affine near two points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.6 (2)–(3).

* `p1kvLoc c`: the local addition `ex(x, v) = σ_{c(x)}⁻¹(σ_{c(x)}(x) + dσ_{c(x)}(x) v)` for a smooth
  `c : S² → S²` with `c(x) ≠ -x`, `σ_c` the stereographic projection from `-c`;
* **`p1kv_exists_cen`**: for `z₁ ≠ z₂` and `w₁ ≠ -z₁`, `w₂ ≠ -z₂` there is such a `c` with `c = w₁`
  near `z₁` and `c = w₂` near `z₂`;
* `p1kvPsi c b`: the chart `φ ∘ M_c - b`; `p1kv_aff`: where `c(x)` is constant the local addition is
  affine in it, for a rotation `M_c`;
* **`p1kv_exists_aff₂`**: for `z₁ ≠ z₂` there are one local addition and charts `ψ₁`, `ψ₂` around
  `z₁`, `z₂` in which it is affine; **`p1kv_exists_affAny`**: the same for any two points, with
  `ψ₁ = ψ₂` when they are equal;
* **`p1kvC_exists`**: the memoir's charts at every smooth centre with two nodes.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The local addition of a centre map -/

section Loc

variable {c : S2 → E3} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ c) (h1 : ∀ x, ‖c x‖ = 1)
  (h2 : ∀ x : S2, 1 + inner ℝ (c x) (x : E3) ≠ 0)

/-- `ex`, read in `ℝ³`. -/
def p1kvE (c : S2 → E3) (p : TangentBundle 𝓘(ℝ, E2) S2) : E3 :=
  p1lG (c p.proj) p.proj (incD p.proj p.2)

/-- `ex`. -/
def p1kvEx (c : S2 → E3) (p : TangentBundle 𝓘(ℝ, E2) S2) : S2 := retr (p1kvE c p)

include h1 h2 in
lemma p1kvE_ne (p : TangentBundle 𝓘(ℝ, E2) S2) : p1kvE c p ≠ 0 := by
  intro h
  have := norm_p1lG (h1 p.proj) (h2 p.proj) (incD p.proj p.2)
  rw [show p1lG (c p.proj) p.proj (incD p.proj p.2) = 0 from h, norm_zero] at this
  exact zero_ne_one this

include h1 h2 in
lemma p1kvEx_coe (p : TangentBundle 𝓘(ℝ, E2) S2) : ((p1kvEx c p : S2) : E3) = p1kvE c p := by
  rw [p1kvEx, ncM_retr_coe (p1kvE_ne h1 h2 p), p1kvE, norm_p1lG (h1 _) (h2 _), inv_one, one_smul]

include hs h1 h2 in
lemma p1kvEx_smooth : ContMDiff 𝓘(ℝ, E2).tangent 𝓘(ℝ, E2) ∞ (p1kvEx c) := by
  intro p
  refine (ncM_contMDiffAt_retr (p1kvE_ne h1 h2 p)).comp p ?_
  have hc : ContMDiffAt 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3) ∞
      (fun p : TangentBundle 𝓘(ℝ, E2) S2 => c p.proj) p :=
    (hs.comp (Bundle.contMDiff_proj _)) p
  have ht : ContMDiffAt 𝓘(ℝ, E2).tangent 𝓘(ℝ, E3 × E3 × E3) ∞
      (fun p : TangentBundle 𝓘(ℝ, E2) S2 => (c p.proj, ((p.proj : S2) : E3), incD p.proj p.2)) p :=
    hc.prodMk_space ((contMDiff_p1l_proj p).prodMk_space (contMDiff_p1l_incD p))
  have hG : ContMDiffAt 𝓘(ℝ, E3 × E3 × E3) 𝓘(ℝ, E3) ∞
      (fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
      (c p.proj, ((p.proj : S2) : E3), incD p.proj p.2) :=
    (contDiffAt_p1lG (q := (c p.proj, ((p.proj : S2) : E3), incD p.proj p.2))
      (h2 p.proj)).contMDiffAt
  exact ContMDiffAt.comp (g := fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
    (f := fun p : TangentBundle 𝓘(ℝ, E2) S2 =>
      (c p.proj, ((p.proj : S2) : E3), incD p.proj p.2)) p hG ht

include h1 h2 in
lemma p1kvEx_zero (q : S2) : p1kvEx c ⟨q, 0⟩ = q := by
  apply Subtype.ext
  rw [p1kvEx_coe h1 h2]
  change p1lG (c q) q (incD q 0) = q
  rw [map_zero, p1lG_zero, p1lSinv_p1lS (h1 q) (norm_eq_of_mem_sphere q) (h2 q)]

include h1 h2 in
lemma p1kvEx_deriv (q : S2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun v : E2 => p1kvEx c ⟨q, v⟩) 0 = ContinuousLinearMap.id ℝ E2 := by
  have hG := hasFDerivAt_p1lG (h1 q) q (h2 q)
  have hl : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun v : E2 => p1lG (c q) q (incD q v)) 0 :=
    hG.differentiableAt.mdifferentiableAt
  have hl' : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E3) (fun v : E2 => p1lG (c q) q (incD q v)) 0 = incD q := by
    rw [mfderiv_eq_fderiv, hG.fderiv]
  have h0 : p1lG (c q) q (incD q 0) = q := by
    rw [map_zero, p1lG_zero, p1lSinv_p1lS (h1 q) (norm_eq_of_mem_sphere q) (h2 q)]
  have hr : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (p1lG (c q) q (incD q 0)) := by
    rw [h0]
    exact (contMDiffAt_retr q).mdifferentiableAt (by simp)
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (retr ∘ fun v : E2 => p1lG (c q) q (incD q v)) 0 = _
  rw [mfderiv_comp 0 hr hl, hl']
  refine ContinuousLinearMap.ext fun e => ?_
  change mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E2) retr (p1lG (c q) q (incD q 0)) (incD q e) = e
  rw [h0]
  exact retrD_incD q e

/-- The inverse of `ex_q`. -/
def p1kvInv (c : S2 → E3) (q y : S2) : E2 :=
  retrD q (fderiv ℝ (p1lSinv (c q)) (p1lS (c q) q) (p1lS (c q) y - p1lS (c q) q))

include hs h1 h2 in
lemma p1kvEx_embedding (q : S2) :
    Topology.IsEmbedding (fun v : {v : TangentSpace 𝓘(ℝ, E2) q //
      (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ (univ : Set (TangentBundle 𝓘(ℝ, E2) S2))} =>
        p1kvEx c ⟨q, v.1⟩) := by
  set T := {v : TangentSpace 𝓘(ℝ, E2) q //
    (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) ∈ (univ : Set (TangentBundle 𝓘(ℝ, E2) S2))}
  set I : Set S2 := {y | 1 + inner ℝ (c q) (y : E3) ≠ 0}
  have hg : Continuous fun v : T => p1kvEx c ⟨q, v.1⟩ := by
    have hi : Continuous fun v : E2 => (⟨q, v⟩ : TangentBundle 𝓘(ℝ, E2) S2) :=
      FiberBundle.continuous_totalSpaceMk E2 (TangentSpace 𝓘(ℝ, E2)) q
    exact ((p1kvEx_smooth hs h1 h2).continuous.comp hi).comp continuous_subtype_val
  have hm : ∀ v : E2, p1kvEx c ⟨q, v⟩ ∈ I := fun v => by
    change 1 + inner ℝ (c q) ((p1kvEx c ⟨q, v⟩ : S2) : E3) ≠ 0
    rw [p1kvEx_coe h1 h2]
    exact p1lG_ne (h1 q) (h2 q) _
  have hiv : ∀ v : E2, p1kvInv c q (p1kvEx c ⟨q, v⟩) = v := fun v => by
    unfold p1kvInv
    rw [p1kvEx_coe h1 h2]
    change retrD q (fderiv ℝ (p1lSinv (c q)) (p1lS (c q) q)
      (p1lS (c q) (p1lG (c q) q (incD q v)) - p1lS (c q) q)) = v
    rw [p1lS_p1lG (h1 q) (h2 q), add_sub_cancel_left, fderiv_p1lSinv_p1lT (h1 q) q (h2 q),
      retrD_incD]
  have hc : ContinuousOn (p1kvInv c q) I := by
    have hS : ContinuousOn (fun y : S2 => p1lS (c q) y) I := by
      intro y hy
      have h1 : ContinuousAt (fun z : E3 => p1lS (c q) z) (y : E3) :=
        (differentiableAt_p1lS hy).continuousAt
      exact (ContinuousAt.comp (g := fun z : E3 => p1lS (c q) z) h1
        continuous_subtype_val.continuousAt).continuousWithinAt
    exact (retrD q).continuous.comp_continuousOn
      ((fderiv ℝ (p1lSinv (c q)) (p1lS (c q) q)).continuous.comp_continuousOn
        (hS.sub continuousOn_const))
  let g' : T → I := fun v => ⟨p1kvEx c ⟨q, v.1⟩, hm v.1⟩
  let h' : I → T := fun y => ⟨p1kvInv c q y, trivial⟩
  have hli : LeftInverse h' g' := fun v => Subtype.ext (hiv v.1)
  have hh' : Continuous h' := (hc.domRestrict).subtype_mk _
  have hg' : Continuous g' := hg.subtype_mk _
  exact Topology.IsEmbedding.subtypeVal.comp (hli.isEmbedding hh' hg')

/-- **The local addition of the centre map `c`**, on all of `TS²`. -/
def p1kvLoc : LocalAddition E2 S2 where
  O := univ
  isOpen := isOpen_univ
  zero_mem _ := trivial
  convex _ := fun _ _ _ _ _ _ _ _ _ => trivial
  ex := p1kvEx c
  smooth := (p1kvEx_smooth hs h1 h2).contMDiffOn
  ex_zero := p1kvEx_zero h1 h2
  deriv_zero := p1kvEx_deriv h1 h2
  embedding := p1kvEx_embedding hs h1 h2

end Loc

/-! ## 2. The centre maps -/

/-- The interpolation `(1 - t) x + t w` between unit vectors `w ≠ -x`. -/
lemma p1kv_interp {x w : S2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : t = 0 ∨ w ≠ -x) :
    0 < ‖(1 - t) • (x : E3) + t • (w : E3)‖ +
      inner ℝ ((1 - t) • (x : E3) + t • (w : E3)) (x : E3) := by
  have hx : inner ℝ (x : E3) (x : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hw : inner ℝ (w : E3) (w : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  set s : ℝ := inner ℝ (w : E3) (x : E3) with hs
  set m : E3 := (1 - t) • (x : E3) + t • (w : E3) with hm
  have hmx : inner ℝ m (x : E3) = (1 - t) + t * s := by
    rw [hm, inner_add_left, inner_smul_left, inner_smul_left, hx, ← hs]; simp
  have hmm : ‖m‖ ^ 2 = (1 - t) ^ 2 + 2 * t * (1 - t) * s + t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hm, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, hx, hw,
      real_inner_comm (w : E3) (x : E3)]
    simp only [RCLike.conj_to_real]
    ring
  have hs1 : s ≤ 1 := by
    have := real_inner_le_norm (w : E3) (x : E3)
    rwa [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one] at this
  rw [hmx]
  rcases h with rfl | hne
  · have := norm_nonneg m; linarith
  have hs2 : -1 < s := by
    have h2 : ‖(w : E3) + x‖ ^ 2 = 2 * (1 + s) := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, hx, hw,
        real_inner_comm (w : E3) (x : E3)]
      ring
    have h3 : (w : E3) + x ≠ 0 := fun h0 => hne (Subtype.ext (eq_neg_of_add_eq_zero_left h0))
    have h4 := pow_pos (norm_pos_iff.2 h3) 2
    linarith
  by_contra hcon
  rw [not_lt] at hcon
  have h5 := norm_nonneg m
  have h6 : ‖m‖ ^ 2 ≤ ((1 - t) + t * s) ^ 2 := by nlinarith
  rw [hmm] at h6
  have h7 : t ^ 2 * (1 - s ^ 2) ≤ 0 := by nlinarith
  have h8 : t * ((1 - s) * (1 + s)) ≤ 0 := by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · by_contra h9
      rw [not_le] at h9
      nlinarith [mul_pos h0 h9]
  rcases hs1.eq_or_lt with h9 | h9
  · rw [h9] at hcon; linarith
  · have h10 : 0 < (1 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
    have h11 : t = 0 := le_antisymm (by
      by_contra h12
      rw [not_le] at h12
      linarith [mul_pos h12 h10]) ht.1
    rw [h11] at hcon; linarith

/-- **A smooth centre map with given values near two points.** -/
theorem p1kv_exists_cen {z₁ z₂ w₁ w₂ : S2} (hz : z₁ ≠ z₂) (hw₁ : w₁ ≠ -z₁) (hw₂ : w₂ ≠ -z₂) :
    ∃ c : S2 → E3, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ c ∧ (∀ x, ‖c x‖ = 1) ∧
      (∀ x : S2, 1 + inner ℝ (c x) (x : E3) ≠ 0) ∧ (∀ᶠ x in 𝓝 z₁, c x = (w₁ : E3)) ∧
      ∀ᶠ x in 𝓝 z₂, c x = (w₂ : E3) := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hzU₁, hzU₂, hd⟩ := t2_separation hz
  -- the cut-off functions
  have key : ∀ {z w : S2} {U : Set S2}, IsOpen U → z ∈ U → w ≠ -z →
      ∃ f : S2 → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ) ∞ f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
        (∀ᶠ x in 𝓝 z, f x = 1) ∧ (∀ x ∉ U, f x = 0) ∧ ∀ x, f x = 0 ∨ w ≠ -x := by
    intro z w U hU hz hw
    have hne : z ≠ -w := fun h => hw (by rw [h, neg_neg])
    obtain ⟨f, h0, h1, h01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E2) (n := ⊤)
      (s := Uᶜ ∪ {-w}) (t := {z}) (hU.isClosed_compl.union isClosed_singleton) isClosed_singleton
      (by rw [disjoint_singleton_right]; rintro (h | h); exacts [h hz, hne h])
    have h0' : ∀ x ∈ Uᶜ ∪ {-w}, f x = 0 := fun x hx =>
      (h0.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    refine ⟨f, f.contMDiff, h01, by rwa [nhdsSet_singleton] at h1, fun x hx => h0' x (Or.inl hx),
      fun x => ?_⟩
    by_cases hx : w = -x
    · exact Or.inl (h0' x (Or.inr (by rw [hx, neg_neg]; rfl)))
    · exact Or.inr hx
  obtain ⟨f, hfs, hf, hf1, hfU, hfw⟩ := key hU₁ hzU₁ hw₁
  obtain ⟨g, hgs, hg, hg1, hgU, hgw⟩ := key hU₂ hzU₂ hw₂
  have hfg : ∀ x, f x = 0 ∨ g x = 0 := fun x => by
    by_cases hx : x ∈ U₁
    · exact Or.inr (hgU x fun h => disjoint_left.1 hd hx h)
    · exact Or.inl (hfU x hx)
  let m : S2 → E3 := fun x => (1 - f x - g x) • (x : E3) + (f x • (w₁ : E3) + g x • (w₂ : E3))
  have hm : ∀ x, ∃ t ∈ Icc (0 : ℝ) 1, ∃ w : S2, (t = 0 ∨ w ≠ -x) ∧
      m x = (1 - t) • (x : E3) + t • (w : E3) := fun x => by
    rcases hfg x with h | h
    · exact ⟨g x, hg x, w₂, hgw x, by simp only [m]; rw [h, zero_smul, zero_add, sub_zero]⟩
    · exact ⟨f x, hf x, w₁, hfw x, by simp only [m]; rw [h, zero_smul, add_zero, sub_zero]⟩
  have hpos : ∀ x, 0 < ‖m x‖ + inner ℝ (m x) (x : E3) := fun x => by
    obtain ⟨t, ht, w, hw, e⟩ := hm x
    rw [e]; exact p1kv_interp ht hw
  have hne : ∀ x, m x ≠ 0 := fun x h => by
    have := hpos x
    rw [h, norm_zero, inner_zero_left, add_zero] at this
    exact lt_irrefl _ this
  have hms : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ m := by
    have hi : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ fun x : S2 => (x : E3) :=
      contMDiff_coe_sphere (m := ∞) (n := 2) (E := E3)
    exact (((contMDiff_const.sub hfs).sub hgs).smul hi).add
      ((hfs.smul contMDiff_const).add (hgs.smul contMDiff_const))
  have hval : ∀ {w : S2} {x : S2}, m x = w → ‖m x‖⁻¹ • m x = (w : E3) := fun {w x} h => by
    rw [h, norm_eq_of_mem_sphere, inv_one, one_smul]
  refine ⟨fun x => ‖m x‖⁻¹ • m x, ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · intro x
    have h : ContDiffAt ℝ ∞ (fun v : E3 => ‖v‖⁻¹ • v) (m x) :=
      ((contDiffAt_id.norm ℝ (hne x)).inv (norm_ne_zero_iff.2 (hne x))).smul contDiffAt_id
    exact h.contMDiffAt.comp x (hms x)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))]
  · have h := norm_pos_iff.2 (hne x)
    rw [inner_smul_left]
    simp only [RCLike.conj_to_real]
    have e : 1 + ‖m x‖⁻¹ * inner ℝ (m x) (x : E3) =
        ‖m x‖⁻¹ * (‖m x‖ + inner ℝ (m x) (x : E3)) := by field_simp
    rw [e]
    exact (mul_pos (inv_pos.2 h) (hpos x)).ne'
  · filter_upwards [hf1] with x hx
    refine hval ?_
    have h := (hfg x).resolve_left (by rw [hx]; exact one_ne_zero)
    simp only [m]; rw [hx, h]; simp
  · filter_upwards [hg1] with x hx
    refine hval ?_
    have h := (hfg x).resolve_right (by rw [hx]; exact one_ne_zero)
    simp only [m]; rw [hx, h]; simp

/-! ## 3. The charts -/

/-- The Möbius map as a homeomorphism. -/
def p1kvHom (c : p1Conf3) : S2 ≃ₜ S2 where
  toFun := p1Mob c
  invFun := p1MobInv c
  left_inv := p1MobInv_p1Mob c
  right_inv := p1Mob_p1MobInv c
  continuous_toFun := (contMDiff_p1Mob_left c).continuous
  continuous_invFun := (contMDiff_p1MobInv_left c).continuous

/-- **The chart `φ ∘ M_c - b`**, `φ` the chart at `e₂`. -/
def p1kvPsi (c : p1Conf3) (b : E2) : OpenPartialHomeomorph S2 E2 :=
  ((p1kvHom c).toOpenPartialHomeomorph.trans (chartAt E2 (pt 2 : S2))).trans
    (Homeomorph.addRight (-b)).toOpenPartialHomeomorph

section Psi

variable (c : p1Conf3) (b : E2)

lemma p1kvPsi_apply (y : S2) : p1kvPsi c b y = φ₂ (p1Mob c y) - b :=
  (sub_eq_add_neg _ _).symm

lemma p1kvPsi_mem {y : S2} : y ∈ (p1kvPsi c b).source ↔ p1Mob c y ∈ (φ₂).source := by
  rw [p1kvPsi, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
    extChartAt_source]
  exact ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ _, h⟩, mem_univ _⟩⟩

lemma p1kvPsi_target : (p1kvPsi c b).target = univ := by
  refine eq_univ_of_forall fun v => ?_
  have ht : (chartAt E2 (pt 2 : S2)).target = univ := by
    have h := S2_target (pt 2)
    simpa only [mfld_simps] using h
  rw [p1kvPsi, OpenPartialHomeomorph.trans_target]
  refine ⟨mem_univ _, ?_⟩
  rw [OpenPartialHomeomorph.trans_target, ht]
  exact ⟨mem_univ _, mem_univ _⟩

lemma p1kvPsi_atlas : p1kvPsi c b ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 := by
  have hb : ContMDiff 𝐈 𝐈 ∞ fun v : E2 => v + b := (contDiff_id.add contDiff_const).contMDiff
  have hb' : ContMDiff 𝐈 𝐈 ∞ fun v : E2 => v + -b := (contDiff_id.add contDiff_const).contMDiff
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  refine ⟨?_, ?_⟩
  · refine hb'.comp_contMDiffOn ((contMDiffOn_chart (I := 𝐈) (x := (pt 2 : S2))).comp
      (contMDiff_p1Mob_left c).contMDiffOn fun y hy => ?_)
    have h := (p1kvPsi_mem c b).1 hy
    rwa [extChartAt_source] at h
  · refine (contMDiff_p1MobInv_left c).comp_contMDiffOn ((contMDiffOn_chart_symm (I := 𝐈)
      (x := (pt 2 : S2))).comp (g := (chartAt E2 (pt 2 : S2)).symm) (f := fun v : E2 => v + - -b)
        ((contDiff_id.add contDiff_const).contMDiff).contMDiffOn fun y hy => ?_)
    rw [p1kvPsi, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.trans_target] at hy
    exact hy.2.1

end Psi

lemma p1kv_rot_S (R : E3 ≃ₗᵢ[ℝ] E3) (w y : E3) : p1lS (R w) (R y) = R (p1lS w y) := by
  simp only [p1lS, R.inner_map_map, map_smul, map_sub]

section Aff

variable {cen : S2 → E3} (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ cen) (h1 : ∀ x, ‖cen x‖ = 1)
  (h2 : ∀ x : S2, 1 + inner ℝ (cen x) (x : E3) ≠ 0)

/-- **Where the centre is `M_c⁻¹(e₂)`, the local addition is the addition of `φ ∘ M_c`.** -/
theorem p1kv_aff_pt {c : p1Conf3} (hc : P1hdIsRot c) (b : E2) {p : S2}
    (hp : cen p = ((p1MobInv c (pt 2) : S2) : E3)) (V : E2) :
    (p1kvLoc hs h1 h2).ex ⟨p, V⟩ ∈ (p1kvPsi c b).source ∧
      p1kvPsi c b ((p1kvLoc hs h1 h2).ex ⟨p, V⟩) =
        p1kvPsi c b p + (show E2 from mfderiv 𝐈 𝐈 (p1kvPsi c b) p V) := by
  obtain ⟨R, -, hR⟩ := hc
  set w := p1MobInv c (pt 2) with hw
  have hRw : R (w : E3) = ((pt 2 : S2) : E3) := by
    have h := p1Mob_p1MobInv c (pt 2)
    rw [← hw, hR] at h
    rw [← h, rotS_coe]
  -- the points of the domain
  have hsrc : ∀ y : S2, 1 + inner ℝ (w : E3) (y : E3) ≠ 0 → p1Mob c y ∈ (φ₂).source := by
    intro y hy
    rw [extChartAt_source]
    have h : (chartAt E2 (pt 2 : S2)).source = {-(pt 2)}ᶜ :=
      stereographic'_source (n := 2) (-(pt 2))
    rw [h]
    intro h'
    have h'' : p1Mob c y = -(pt 2) := h'
    rw [hR] at h''
    apply hy
    have e : R (y : E3) = -((pt 2 : S2) : E3) := by rw [← rotS_coe, h'']; rfl
    have e2 := R.inner_map_map (w : E3) (y : E3)
    rw [hRw, e, inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at e2
    rw [← e2]; norm_num
  have hval : ∀ y : S2, 1 + inner ℝ (w : E3) (y : E3) ≠ 0 →
      chartV (pt 2 : S2) (φ₂ (p1Mob c y)) = R (p1lS w y) := fun y hy => by
    rw [chartV_extChartAt _ (hsrc y hy), ← hRw, ← p1kv_rot_S, hR, rotS_coe]
  have hpw : 1 + inner ℝ (w : E3) (p : E3) ≠ 0 := by rw [← hp]; exact h2 p
  have hex : ∀ V : E2, ((p1kvEx cen ⟨p, V⟩ : S2) : E3) = p1lG w p (incD p V) := fun V => by
    rw [p1kvEx_coe h1 h2, p1kvE]; simp only; rw [hp]
  have hn : ‖(w : E3)‖ = 1 := norm_eq_of_mem_sphere w
  have hne : ∀ V : E2, 1 + inner ℝ (w : E3) ((p1kvEx cen ⟨p, V⟩ : S2) : E3) ≠ 0 := fun V => by
    rw [hex]; exact p1lG_ne hn hpw _
  refine ⟨(p1kvPsi_mem c b).2 (hsrc _ (hne V)), ?_⟩
  let f : E2 → E2 := fun V => p1kvPsi c b (p1kvEx cen ⟨p, V⟩) - p1kvPsi c b p
  have hf : ∀ V, chartV (pt 2 : S2) (f V) = R (p1lT w p (incD p V)) := fun V => by
    change chartV (pt 2 : S2) (p1kvPsi c b (p1kvEx cen ⟨p, V⟩) - p1kvPsi c b p) = _
    rw [p1kvPsi_apply, p1kvPsi_apply, sub_sub_sub_cancel_right, map_sub, hval _ (hne V),
      hval p hpw, hex, p1lS_p1lG hn hpw, map_add, add_sub_cancel_left]
  have hinj : Injective (chartV (pt 2 : S2)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h := inner_chartV (pt 2 : S2) v v
    rw [hv, inner_zero_left] at h
    exact inner_self_eq_zero.1 h.symm
  have hsm : ∀ (t : ℝ) (V : E2), f (t • V) = t • f V := fun t V => hinj (by
    rw [hf, map_smul (chartV (pt 2 : S2)), hf, map_smul, p1lT, map_smul, map_smul]; rfl)
  -- the derivative at `0`
  have hd1 : MDifferentiableAt 𝐈 𝐈 (fun v : E2 => p1kvEx cen ⟨p, v⟩) 0 := by
    have hi : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun v : E2 => p1lG w p (incD p v) := by
      have a : ContDiff ℝ ∞ fun v : E2 => p1lG w p (incD p v) := contDiff_iff_contDiffAt.2 fun v =>
        ContDiffAt.comp (g := fun q : E3 × E3 × E3 => p1lG q.1 q.2.1 q.2.2)
          (f := fun v : E2 => ((w : E3), ((p : E3), incD p v))) v
          (contDiffAt_p1lG (q := ((w : E3), ((p : E3), incD p v))) hpw)
          (contDiffAt_const.prodMk (contDiffAt_const.prodMk (incD p).contDiff.contDiffAt))
      exact a.contMDiff
    have e : (fun v : E2 => p1kvEx cen ⟨p, v⟩) = fun v => retr (p1lG w p (incD p v)) :=
      funext fun v => by rw [← hex, retr_coe]
    rw [e]
    have hne' : p1lG (w : E3) p (incD p 0) ≠ 0 := fun h => by
      have := norm_p1lG hn hpw (incD p 0)
      rw [h, norm_zero] at this; exact zero_ne_one this
    exact ((ncM_contMDiffAt_retr hne').comp (0 : E2) (hi 0)).mdifferentiableAt (by simp)
  have hex0 : p1kvEx cen ⟨p, (0 : E2)⟩ = p := p1kvEx_zero h1 h2 p
  have hd2 : MDifferentiableAt 𝐈 𝐈 (p1kvPsi c b) (p1kvEx cen ⟨p, (0 : E2)⟩) := by
    rw [hex0]
    exact ((contMDiffOn_of_mem_maximalAtlas (p1kvPsi_atlas c b)).contMDiffAt
      ((p1kvPsi c b).open_source.mem_nhds ((p1kvPsi_mem c b).2 (hsrc p hpw)))).mdifferentiableAt
        (by simp)
  have hd3 := mfderiv_comp (I' := 𝐈) (0 : E2) hd2 hd1
  have hd4 : MDifferentiableAt 𝐈 𝐈 (p1kvPsi c b ∘ fun v : E2 => p1kvEx cen ⟨p, v⟩) (0 : E2) :=
    hd2.comp (0 : E2) hd1
  have hd5 : HasFDerivAt f (mfderiv 𝐈 𝐈 (p1kvPsi c b) p : E2 →L[ℝ] E2) 0 := by
    have k := (mdifferentiableAt_iff_differentiableAt.1 hd4).hasFDerivAt
    rw [← mfderiv_eq_fderiv, hd3] at k
    have k2 := k.sub_const (p1kvPsi c b p)
    refine k2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    have h3 := congrArg (fun T : E2 →L[ℝ] E2 => T v) (p1kvEx_deriv h1 h2 p)
    change (mfderiv 𝐈 𝐈 (p1kvPsi c b) (p1kvEx cen ⟨p, (0 : E2)⟩) : E2 →L[ℝ] E2)
      ((mfderiv 𝐈 𝐈 (fun v : E2 => p1kvEx cen ⟨p, v⟩) 0 : E2 →L[ℝ] E2) v) = _
    rw [show (mfderiv 𝐈 𝐈 (fun v : E2 => p1kvEx cen ⟨p, v⟩) 0 : E2 →L[ℝ] E2) v = v from h3]
    have key : ∀ {q q' : S2}, q = q' → ∀ X : E2, (mfderiv 𝐈 𝐈 (p1kvPsi c b) q X : E2) =
        (mfderiv 𝐈 𝐈 (p1kvPsi c b) q' X : E2) := by rintro q _ rfl X; rfl
    exact key hex0 v
  have hlin : f V = (mfderiv 𝐈 𝐈 (p1kvPsi c b) p : E2 →L[ℝ] E2) V := by
    have hg : HasDerivAt (fun t : ℝ => t • V) V 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const V
    have h0 : (0 : ℝ) • V = 0 := zero_smul ℝ V
    have hd6 : HasFDerivAt f (mfderiv 𝐈 𝐈 (p1kvPsi c b) p : E2 →L[ℝ] E2) ((0 : ℝ) • V) := by
      rw [h0]; exact hd5
    have k1 : HasDerivAt (fun t : ℝ => f (t • V))
        ((mfderiv 𝐈 𝐈 (p1kvPsi c b) p : E2 →L[ℝ] E2) V) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => t • V) (0 : ℝ) hd6 hg
    have k2 : HasDerivAt (fun t : ℝ => f (t • V)) (f V) 0 := by
      have : (fun t : ℝ => f (t • V)) = fun t => t • f V := funext fun t => hsm t V
      rw [this]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const (f V)
    exact k2.unique k1
  change p1kvPsi c b (p1kvEx cen ⟨p, V⟩) = _
  rw [← sub_eq_iff_eq_add']
  exact hlin

/-- **The local addition is affine in `φ ∘ M_c - b`**, if the centre is `M_c⁻¹(e₂)` near the zero
of this chart. -/
theorem p1kv_aff {c : p1Conf3} (hc : P1hdIsRot c) {b : E2} {z : S2}
    (hz : p1Mob c z ∈ (φ₂).source) (hb : φ₂ (p1Mob c z) = b)
    (h : ∀ᶠ p in 𝓝 z, cen p = ((p1MobInv c (pt 2) : S2) : E3)) :
    P1kjAff (p1kvLoc hs h1 h2) (p1kvPsi c b) := by
  set ψ := p1kvPsi c b with hψ
  have hzs : z ∈ ψ.source := (p1kvPsi_mem c b).2 hz
  have hz0 : ψ z = 0 := by rw [hψ, p1kvPsi_apply, hb, sub_self]
  have h0 : (0 : E2) ∈ ψ.target := by rw [hψ, p1kvPsi_target]; trivial
  have hsz : ψ.symm 0 = z := by rw [← hz0, ψ.left_inv hzs]
  have hev : ∀ᶠ v in 𝓝 (0 : E2), cen (ψ.symm v) = ((p1MobInv c (pt 2) : S2) : E3) :=
    (ψ.continuousAt_symm h0).eventually (by rw [hsz]; exact h)
  obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, fun p hp hp' V _ => ?_⟩
  have k := H (y := ψ p) (by rwa [dist_zero_right])
  rw [ψ.left_inv hp] at k
  exact p1kv_aff_pt hs h1 h2 hc b k V

end Aff

/-- **One local addition for two points.**  Let `z₁ ≠ z₂` and let `M₁`, `M₂` be rotations with
`M_i z_i ≠ -e₂`.  There is a local addition which for all `z` near `z_i` is affine in the chart
`φ ∘ M_i - φ(M_i z)`. -/
theorem p1kv_exists_affRot' {z₁ z₂ : S2} (hz : z₁ ≠ z₂) {c₁ c₂ : p1Conf3} (hc₁ : P1hdIsRot c₁)
    (hc₂ : P1hdIsRot c₂) (h₁ : p1Mob c₁ z₁ ∈ (φ₂).source) (h₂ : p1Mob c₂ z₂ ∈ (φ₂).source) :
    ∃ L : LocalAddition E2 S2, (∃ (cen : S2 → E3) (hs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ cen)
      (h1 : ∀ x, ‖cen x‖ = 1) (h2 : ∀ x : S2, 1 + inner ℝ (cen x) (x : E3) ≠ 0),
        L = p1kvLoc hs h1 h2) ∧
      (∀ᶠ z in 𝓝 z₁, P1kjAff L (p1kvPsi c₁ (φ₂ (p1Mob c₁ z)))) ∧
      ∀ᶠ z in 𝓝 z₂, P1kjAff L (p1kvPsi c₂ (φ₂ (p1Mob c₂ z))) := by
  have key : ∀ {c : p1Conf3} {z : S2}, P1hdIsRot c → p1Mob c z ∈ (φ₂).source →
      p1MobInv c (pt 2) ≠ -z := by
    rintro c z ⟨R, -, hR⟩ h e
    rw [extChartAt_source] at h
    refine ncM_neg_not_mem_chart (pt 2) (?_ : -(pt 2) ∈ _)
    have h1 := congrArg (p1Mob c) e
    rw [p1Mob_p1MobInv, hR] at h1
    have h2 : p1Mob c z = -(pt 2) := by
      rw [h1, hR]
      refine Subtype.ext ?_
      change R (z : E3) = -(R (-(z : E3)))
      rw [map_neg, neg_neg]
    rwa [h2] at h
  have hop : ∀ {c : p1Conf3} {z : S2}, p1Mob c z ∈ (φ₂).source →
      ∀ᶠ z' in 𝓝 z, p1Mob c z' ∈ (φ₂).source := fun {c z} h =>
    (contMDiff_p1Mob_left c).continuous.continuousAt.eventually
      ((isOpen_extChartAt_source (I := 𝐈) _).mem_nhds h)
  obtain ⟨cen, hs, h1, h2, a1, a2⟩ := p1kv_exists_cen hz (key hc₁ h₁) (key hc₂ h₂)
  refine ⟨p1kvLoc hs h1 h2, ⟨cen, hs, h1, h2, rfl⟩, ?_, ?_⟩
  · filter_upwards [a1.eventually_nhds, hop h₁] with z hz hz'
    exact p1kv_aff hs h1 h2 hc₁ hz' rfl hz
  · filter_upwards [a2.eventually_nhds, hop h₂] with z hz hz'
    exact p1kv_aff hs h1 h2 hc₂ hz' rfl hz

/-- **One local addition for two points**, on all of `TS²`. -/
theorem p1kv_exists_affRot {z₁ z₂ : S2} (hz : z₁ ≠ z₂) {c₁ c₂ : p1Conf3} (hc₁ : P1hdIsRot c₁)
    (hc₂ : P1hdIsRot c₂) (h₁ : p1Mob c₁ z₁ ∈ (φ₂).source) (h₂ : p1Mob c₂ z₂ ∈ (φ₂).source) :
    ∃ L : LocalAddition E2 S2, L.O = univ ∧
      (∀ᶠ z in 𝓝 z₁, P1kjAff L (p1kvPsi c₁ (φ₂ (p1Mob c₁ z)))) ∧
      ∀ᶠ z in 𝓝 z₂, P1kjAff L (p1kvPsi c₂ (φ₂ (p1Mob c₂ z))) := by
  obtain ⟨L, ⟨cen, hs, h1, h2, rfl⟩, a1, a2⟩ := p1kv_exists_affRot' hz hc₁ hc₂ h₁ h₂
  exact ⟨_, rfl, a1, a2⟩

/-- The case of one point. -/
theorem p1kv_exists_affRot_one {z : S2} {c : p1Conf3} (hc : P1hdIsRot c)
    (h : p1Mob c z ∈ (φ₂).source) : ∃ L : LocalAddition E2 S2, L.O = univ ∧
      ∀ᶠ z' in 𝓝 z, P1kjAff L (p1kvPsi c (φ₂ (p1Mob c z'))) := by
  obtain ⟨z₂, hz₂⟩ : ∃ z₂ : S2, z ≠ z₂ := ⟨-z, (ne_neg_of_mem_unit_sphere ℝ z)⟩
  obtain ⟨c₂, hc₂, e⟩ := p1hd_exists_rot z₂ (pt 2)
  obtain ⟨L, hO, hL, -⟩ := p1kv_exists_affRot hz₂ hc hc₂ h
    (by rw [e]; exact mem_extChartAt_source _)
  exact ⟨L, hO, hL⟩

/-- **A local addition which is affine near two points.**  For `z₁ ≠ z₂` in `S²` there are one local
addition `L`, on all of `TS²`, and charts `ψ₁`, `ψ₂` around `z₁`, `z₂` with `ψ_i(z_i) = 0`, such
that `exp` is the addition in both charts. -/
theorem p1kv_exists_aff₂ {z₁ z₂ : S2} (hz : z₁ ≠ z₂) :
    ∃ (L : LocalAddition E2 S2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2), L.O = univ ∧
      ψ₁ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 ∧ ψ₂ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 ∧
      (z₁ ∈ ψ₁.source ∧ ψ₁ z₁ = 0) ∧ (z₂ ∈ ψ₂.source ∧ ψ₂ z₂ = 0) ∧
      P1kjAff L ψ₁ ∧ P1kjAff L ψ₂ := by
  obtain ⟨c₁, hc₁, e₁⟩ := p1hd_exists_rot z₁ (pt 2)
  obtain ⟨c₂, hc₂, e₂⟩ := p1hd_exists_rot z₂ (pt 2)
  have m₁ : p1Mob c₁ z₁ ∈ (φ₂).source := by rw [e₁]; exact mem_extChartAt_source _
  have m₂ : p1Mob c₂ z₂ ∈ (φ₂).source := by rw [e₂]; exact mem_extChartAt_source _
  obtain ⟨L, hO, h₁, h₂⟩ := p1kv_exists_affRot hz hc₁ hc₂ m₁ m₂
  exact ⟨L, _, _, hO, p1kvPsi_atlas _ _, p1kvPsi_atlas _ _,
    ⟨(p1kvPsi_mem _ _).2 m₁, by rw [p1kvPsi_apply, sub_self]⟩,
    ⟨(p1kvPsi_mem _ _).2 m₂, by rw [p1kvPsi_apply, sub_self]⟩, h₁.self_of_nhds, h₂.self_of_nhds⟩

/-- **The same for any two points**, equal or not. -/
theorem p1kv_exists_affAny (z₁ z₂ : S2) :
    ∃ (L : LocalAddition E2 S2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2),
      ψ₁ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 ∧ ψ₂ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2 ∧
      (z₁ ∈ ψ₁.source ∧ ψ₁ z₁ = 0) ∧ (z₂ ∈ ψ₂.source ∧ ψ₂ z₂ = 0) ∧
      P1kjAff L ψ₁ ∧ P1kjAff L ψ₂ := by
  by_cases hz : z₁ = z₂
  · subst hz
    obtain ⟨L, ψ, h1, h2, h3⟩ := p1kj_exists_aff z₁
    exact ⟨L, ψ, ψ, h1, h1, h2, h2, h3, h3⟩
  · obtain ⟨L, ψ₁, ψ₂, -, h⟩ := p1kv_exists_aff₂ hz
    exact ⟨L, ψ₁, ψ₂, h⟩

/-! ## 4. The charts with two nodes -/

/-- **The memoir's charts exist at every smooth centre with two nodes**, with no condition on the
two nodal values: after an automorphism `f` of the domain there are a local addition, charts at the
nodal values, a frame and a bound `ε` such that the chart exists for all radii `r, s ≤ ε`. -/
theorem p1kvC_exists (B : P1hiBase) (Q : P1hiExt B) (m : Fin 3) (u : chain3.X.S → S2)
    (hreg : P1jcReg (chain3Dom (p1cdTau m)) 3 (B.CC.δ 0) u)
    (hm : ∀ x y, s(x, y) ∈ chain3.X.nodes → u x = u y)
    (hA0 : (chain3Dom (p1cdTau m)).area omS2 u (NTSph.comp chain3.k 0 (pt 0)) = p1soA)
    (hA1 : (chain3Dom (p1cdTau m)).area omS2 u (NTSph.comp chain3.k 1 (pt 0)) = 0)
    (hA2 : (chain3Dom (p1cdTau m)).area omS2 u (NTSph.comp chain3.k 2 (pt 0)) = 0)
    (hs : ∀ i, ContMDiff 𝐈 𝐈 ∞ (p1cgCmp u i)) :
    ∃ (u' : chain3.X.S → S2) (f : (chain3Dom (p1cdTau m)).Iso (chain3Dom (p1cdTau m))),
      (∀ z : chain3.X.S, u' z = u (f.φ z)) ∧
      ∃ (L : LocalAddition E2 S2) (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2)
        (Θ : chain3.X.S → E2 →L[ℝ] E2), P1kjCenC L u' Θ ψ₁ ψ₂ ∧
          ∃ ε > 0, ∀ r s, 0 < r → 0 < s → r ≤ ε → s ≤ ε →
            ∃ Ψ, P1kjChartC Q L u' Θ ψ₁ ψ₂ (p1cdTau m) r s Ψ := by
  obtain ⟨u', f, hf, H⟩ := p1kjC_all B Q m u hreg hm hA0 hA1 hA2 hs
  obtain ⟨L, ψ₁, ψ₂, a1, a2, b1, b2, c1, c2⟩ :=
    p1kv_exists_affAny (p1cgCmp u' 0 (pt 2)) (p1cgCmp u' 2 (pt 2))
  obtain ⟨Θ, R₁, R₂, hC, ε, hε, h⟩ := H L ψ₁ ψ₂ a1 a2 b1 b2 c1 c2
  exact ⟨u', f, hf, L, _, _, Θ, hC, ε, hε, h⟩

end GWMemoir
