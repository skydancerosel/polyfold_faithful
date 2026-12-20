import GWMemoir.P1NN71

/-!
# The parameter map of the transition between two ghost-bubble charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57, and
Lemmas 3.14–3.17 (the implicit functions `λ(a, η)`, `a′(a, η)` of the transitions between
charts of the same type), for the ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The neck part of the transition (`GWMemoir.P1NN71`) is `(a, x) ↦ Φ(P(a, x), [Ξ(a, NB x + b)]_k)`
with `Φ` the map of Theorem 2.57 for the inverse neck data (parameter `(a′, v) ∈ ℂ × ℝ²`) and
`P(a, x) = (a′(a, Z(v x)), v x)`:

* `v x = κ₀ + G x ∈ ℝ²` is the chart value of the moved stabilization point `Q(x)` on the main
  sphere over `a = 0` (`GWMemoir.p1nn_q0_fun`, `GWMemoir.p1nl_pair_data`); by
  `GWMemoir.p1nc_lf_usa_unique` the moved point over `a ≠ 0` is `Ψ_a(Q(x))`, with the same `Q`;
* `Z(v) = χ(ψ⁻¹ v)` is the coordinate of `Q` used by the neck data, and
  `a′(a, z) = p1ncLfA a z` the gluing parameter of the second chart
  (`GWMemoir.p1nc_lf_tau_ne`).

`G` is sc-smooth on `E_{u₀}` (an implicit function in evaluation maps), not `C^∞` on the base
level, so `P` is sc-smooth into the finite-dimensional space `ℂ × ℝ²` (chain rule with the
`C^∞` map `(a, w) ↦ (a′(a, Z w), w)`).

## Main results

* **`p1nex_isScSmooth_famCompSc`**: `x ↦ Φ(P x, ξ x)` is sc-smooth for `Φ` sc-smooth on `O ⊕ E`,
  `P` sc-smooth with values in `O`, `ξ` sc-smooth.
* `p1nexIota`: `(a, x) ↦ (a, ι x)`, `ι : E_{u₀} → blocks`; **`p1nexNkE`**,
  **`p1nex_isScSmooth_NkE`**: the neck part on the chart `ℂ ⊕ E_{u₀}`, sc-smooth on every
  sc-domain inside `{|a| < 1/2} × E_{u₀}` on which `P` is sc-smooth with values in `O`.
* `p1nexBv`, `p1nexZe`, **`p1nex_contDiff_Ze`**, `p1nexZe_eq`: a function `C^∞` near `κ₀`,
  cut off to a `C^∞` function on `ℝ²` equal to it near `κ₀`.
* **`p1nexPar`**, **`p1nex_par_ev`**: the parameter map `P(a, x) = (a′(a, Z(v x)), v x)`; on an
  open set `U ∋ (0, x)` (for every `x` with `v x` near `κ₀`) it is sc-smooth, `P(0, x) = (0, v x)`,
  `a′ ≠ 0` for `a ≠ 0`, `|a′| < 1/2` and `c(a′) = Λ̃(c(a), Z) c(a)`.
* **`p1nex_neck_lift`**: for the inverse neck data of Theorem 2.57 at `z₀ = Z(κ₀)` there are an
  open `U ∋ (0, x)` (all `x` with `v x` near `κ₀`) and data `H` such that the neck part with
  `Φ = h257_Φ (p1ncLfData H)` and `P = p1nexPar Z v` is sc-smooth on `U`, across `a = 0`;
  witness `p1nex_neck_lift_witness`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Polyfold Polyfold.CylinderSobolev MeasureTheory Metric
open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

/-! ## 1. Composition with an sc-smooth finite-dimensional parameter -/

section Comp

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {X Y : ScBanach} {U : Set (X 0)}

/-- **Composition with an sc-smooth family map**: for `Φ` sc-smooth on `O ⊕ Y`, an sc-smooth
`P : U → O` (into the finite-dimensional `W`) and an sc-smooth `ξ : U → Y`, `x ↦ Φ(P x, ξ x)` is
sc-smooth. -/
theorem p1nex_isScSmooth_famCompSc (hU : IsScDomain X U) {O : Set W} (hO : IsOpen O)
    {Φ : ((ScBanach.const W).prod Y) 0 → Y 0} (hΦ : IsScSmooth (famDom Y O) Φ)
    {P : X 0 → W} (hP : IsScSmooth (F := ScBanach.const W) U P) (hPO : MapsTo P U O)
    {ξ : X 0 → Y 0} (hξ : IsScSmooth U ξ) :
    IsScSmooth U (fun x => Φ (P x, ξ x)) :=
  hΦ.comp hU (isScDomain_famDom (X := Y) hO) (hP.scPair hU hξ) fun x hx => hPO hx

/-- **A `C^∞` map of an sc-smooth finite-dimensional map**: for `f : U → V` sc-smooth into a
finite-dimensional `V`, with values in an open `N`, and `g` `C^∞` on `N`, `g ∘ f` is
sc-smooth. -/
theorem p1nex_isScSmooth_contDiffOn_comp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hU : IsScDomain X U) {f : X 0 → V}
    (hf : IsScSmooth (F := ScBanach.const V) U f) {N : Set V} (hN : IsOpen N)
    (hfN : MapsTo f U N) {g : V → W} (hg : ContDiffOn ℝ ∞ g N) :
    IsScSmooth (F := ScBanach.const W) U (g ∘ f) := by
  have hNd : IsScDomain (ScBanach.const V) N := p1nsi_isScDomain hN
  have hg' : IsScSmooth (E := ScBanach.const V) (F := ScBanach.const W) N g :=
    IsScSmooth.of_contDiffOn_finiteDimensional hNd hg
  exact hg'.comp hU hNd hf hfN

end Comp

/-! ## 2. The neck part on the chart `ℂ ⊕ E_{u₀}` -/

section NeckE

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β : ℝ → ℝ} (hβ : IsCutoff β)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  {κ D : ℝ} (hW : P1ndtWt δ κ D) (b : (p1ndtD2 δ h0 hmono) 0)

/-- **`(a, x) ↦ (a, ι x)`**, `ι : E_{u₀} → blocks` the inclusion. -/
def p1nexIota : ScOperator ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD))
    ((ScBanach.const ℂ).prod (blocks A δ h0 hmono)) :=
  (ScOperator.id _).prodMap (p1n_isScSubspace_Eu hA δ h0 hmono hD).inclOp

lemma p1nexIota_apply (p : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :
    p1nexIota hA δ h0 hmono hD 0 p = (p.1, p.2.1) := rfl

/-- The domain `{|a| < 1/2} × E_{u₀}`. -/
abbrev p1nexDomE : Set (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :=
  famDom (p1NEuSc hA δ h0 hmono hD) p1ndtBall

/-- **The neck part on the chart**: `(a, x) ↦ Φ(P(a, x), [Ξ(a, NB(ι x) + b)]_k)`. -/
def p1nexNkE (Φ : ((ScBanach.const (ℂ × W)).prod (scPair δ h0 hmono)) 0 → (scPair δ h0 hmono) 0)
    (P : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 → ℂ × W) (k : Fin 2)
    (p : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) : (scPair δ h0 hmono) 0 :=
  Φ (P p, p1nexQk δ h0 hmono k 0
    (p1nexXiB (A := A) hG hβ δ h0 hmono hW b (p1nexIota hA δ h0 hmono hD 0 p)))

/-- **The neck part on the chart is sc-smooth** on every sc-domain `U ⊆ {|a| < 1/2} × E_{u₀}`
on which `P` is sc-smooth with values in `O`, for `Φ` sc-smooth on `O ⊕ E`. -/
theorem p1nex_isScSmooth_NkE (hb : b ∈ (p1ndtD2 δ h0 hmono).smooth)
    {U : Set (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0)}
    (hU : IsScDomain _ U) (hUs : U ⊆ p1nexDomE hA δ h0 hmono hD) {O : Set (ℂ × W)}
    (hO : IsOpen O)
    {Φ : ((ScBanach.const (ℂ × W)).prod (scPair δ h0 hmono)) 0 → (scPair δ h0 hmono) 0}
    (hΦ : IsScSmooth (famDom (scPair δ h0 hmono) O) Φ)
    {P : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 → ℂ × W}
    (hP : IsScSmooth (F := ScBanach.const (ℂ × W)) U P) (hPO : MapsTo P U O) (k : Fin 2) :
    IsScSmooth U (p1nexNkE hA hG hβ δ h0 hmono hD hW b Φ P k) := by
  have hDom := isScDomain_famDom (X := blocks A δ h0 hmono) p1ndt_isOpen_ball
  have hXi := p1nex_isScSmooth_XiB (A := A) hG hβ δ h0 hmono hW b hb
  have hι : IsScSmooth U (p1nexIota hA δ h0 hmono hD 0) :=
    (p1nexIota hA δ h0 hmono hD).isScSmooth hU
  have hXiU : IsScSmooth U
      (fun p => p1nexXiB (A := A) hG hβ δ h0 hmono hW b (p1nexIota hA δ h0 hmono hD 0 p)) :=
    hXi.comp hU hDom hι fun p hp => hUs hp
  have hQ : IsScSmooth U (fun p => p1nexQk δ h0 hmono k 0
      (p1nexXiB (A := A) hG hβ δ h0 hmono hW b (p1nexIota hA δ h0 hmono hD 0 p))) :=
    ((p1nexQk δ h0 hmono k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hXiU
      fun _ _ => mem_univ _
  exact p1nex_isScSmooth_famCompSc hU hO hΦ hP hPO hQ

end NeckE

/-! ## 3. A cut-off extension on `ℝ²` -/

section Bump

/-- The bump `ψ(2 − 4‖v − κ₀‖²/r²)`: `1` for `‖v − κ₀‖ ≤ r/2`, `0` for `‖v − κ₀‖² ≥ r²/2`. -/
def p1nexBv (κ₀ : E2) (r : ℝ) (v : E2) : ℝ :=
  Real.smoothTransition (2 - 4 * ‖v - κ₀‖ ^ 2 / r ^ 2)

/-- `Z` cut off by the bump. -/
def p1nexZe (κ₀ : E2) (r : ℝ) (Z : E2 → ℂ) (v : E2) : ℂ := (p1nexBv κ₀ r v : ℂ) * Z v

variable {κ₀ : E2} {r : ℝ}

lemma p1nex_contDiff_Bv (κ₀ : E2) (r : ℝ) : ContDiff ℝ ∞ (p1nexBv κ₀ r) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub
    ((contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const
      _))

lemma p1nexBv_one (hr : 0 < r) {v : E2} (hv : ‖v - κ₀‖ ≤ r / 2) : p1nexBv κ₀ r v = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hr2 : 0 < r ^ 2 := by positivity
  have hs : ‖v - κ₀‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [le_sub_comm, div_le_iff₀ hr2]
  nlinarith

lemma p1nexZe_eq (hr : 0 < r) (Z : E2 → ℂ) {v : E2} (hv : ‖v - κ₀‖ ≤ r / 2) :
    p1nexZe κ₀ r Z v = Z v := by
  rw [p1nexZe, p1nexBv_one hr hv]; simp

/-- **The cut-off function is `C^∞` on `ℝ²`** when `Z` is `C^∞` on the ball of radius `r`. -/
theorem p1nex_contDiff_Ze (hr : 0 < r) {Z : E2 → ℂ}
    (hZ : ∀ v, ‖v - κ₀‖ < r → ContDiffAt ℝ ∞ Z v) : ContDiff ℝ ∞ (p1nexZe κ₀ r Z) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  have hB : ContDiff ℝ ∞ (fun v => (p1nexBv κ₀ r v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (p1nex_contDiff_Bv κ₀ r)
  by_cases hv : ‖v - κ₀‖ < r
  · exact hB.contDiffAt.mul (hZ v hv)
  · push_neg at hv
    have hopen : IsOpen {w : E2 | r ^ 2 / 2 < ‖w - κ₀‖ ^ 2} :=
      isOpen_lt continuous_const ((continuous_norm.comp (continuous_id.sub continuous_const)).pow 2)
    have hr2 : 0 < r ^ 2 := by positivity
    have hmem : v ∈ {w : E2 | r ^ 2 / 2 < ‖w - κ₀‖ ^ 2} := by
      show r ^ 2 / 2 < ‖v - κ₀‖ ^ 2
      nlinarith
    have hev : ∀ᶠ w in 𝓝 v, p1nexZe κ₀ r Z w = 0 := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      have hw' : r ^ 2 / 2 < ‖w - κ₀‖ ^ 2 := hw
      have h0 : p1nexBv κ₀ r w = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        rw [sub_nonpos, le_div_iff₀ hr2]
        nlinarith
      simp [p1nexZe, h0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end Bump

/-! ## 4. The parameter map -/

section Par

variable {X : ScBanach}

/-- **The parameter map** `P(a, x) = (a′(a, Z(v x)), v x)`, `a′ = p1ncLfA`. -/
def p1nexPar (Z : E2 → ℂ) (v : X 0 → E2) (p : ((ScBanach.const ℂ).prod X) 0) : ℂ × E2 :=
  (p1ncLfA p.1 (Z (v p.2)), v p.2)

lemma p1nexPar_zero (Z : E2 → ℂ) (v : X 0 → E2) (x : X 0) :
    p1nexPar Z v ((0 : ℂ), x) = ((0 : ℂ), v x) := by
  simp [p1nexPar, p1ncLfA_zero]

/-- The `C^∞` map `(a, w) ↦ (a′(a, Z w), w)`. -/
def p1nexParF (Z : E2 → ℂ) (q : ℂ × E2) : ℂ × E2 := (p1ncLfA q.1 (Z q.2), q.2)

lemma p1nexPar_eq (Z : E2 → ℂ) (v : X 0 → E2) :
    p1nexPar Z v = p1nexParF Z ∘ fun p : ((ScBanach.const ℂ).prod X) 0 => (p.1, v p.2) := rfl

variable {z₀ : ℂ} {κ₀ : E2}

/-- **The good set of the parameter map**: an open `N ∋ (0, κ₀)` in `ℂ × ℝ²` on which
`(a, w) ↦ (a′(a, Z w), w)` is `C^∞`, `|a′| < 1/2`, `a′ ≠ 0` for `a ≠ 0` and
`c(a′) = Λ̃(c(a), Z w) c(a)`. -/
theorem p1nex_parF_ev (hz0 : z₀ ≠ 0) (hD : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    {Z : E2 → ℂ} (hZ : ContDiff ℝ ∞ Z) (hZκ : Z κ₀ = z₀) :
    ∃ N : Set (ℂ × E2), IsOpen N ∧ ((0 : ℂ), κ₀) ∈ N ∧ ContDiffOn ℝ ∞ (p1nexParF Z) N ∧
      ∀ q ∈ N, ‖p1ncLfA q.1 (Z q.2)‖ < 1 / 2 ∧ (q.1 ≠ 0 → p1ncLfA q.1 (Z q.2) ≠ 0) ∧
        sdnl_cZ (p1ncLfA q.1 (Z q.2)) = p1ncLfCt (sdnl_cZ q.1) (Z q.2) * sdnl_cZ q.1 := by
  have hev := p1nc_lf_b_ev hz0 hD hl
  obtain ⟨S, hSn, hSo, hS0⟩ := _root_.eventually_nhds_iff.1 hev
  have hjc : Continuous (fun q : ℂ × E2 => (q.1, Z q.2)) :=
    continuous_fst.prodMk (hZ.continuous.comp continuous_snd)
  have hS0' : ((0 : ℂ), κ₀) ∈ (fun q : ℂ × E2 => (q.1, Z q.2)) ⁻¹' S := by
    show ((0 : ℂ), Z κ₀) ∈ S
    rw [hZκ]; exact hS0
  refine ⟨(fun q : ℂ × E2 => (q.1, Z q.2)) ⁻¹' S, hSo.preimage hjc, hS0', ?_, fun q hq => ?_⟩
  · intro q hq
    have hq' : (q.1, Z q.2) ∈ S := hq
    obtain ⟨hA, -, -, -⟩ := hSn _ hq'
    have h1 : ContDiffAt ℝ ∞ (fun q : ℂ × E2 => p1ncLfA q.1 (Z q.2)) q :=
      ContDiffAt.comp (g := fun x : ℂ × ℂ => p1ncLfA x.1 x.2)
        (f := fun q : ℂ × E2 => (q.1, Z q.2)) q hA
        (contDiffAt_fst.prodMk (hZ.contDiffAt.comp q contDiffAt_snd))
    exact (h1.prodMk contDiffAt_snd).contDiffWithinAt
  · have hq' : (q.1, Z q.2) ∈ S := hq
    obtain ⟨-, h1, h2, h3⟩ := hSn _ hq'
    exact ⟨h1, h2, h3⟩

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The parameter map near `{0} × {v ≈ κ₀}`**: for `v` sc-smooth and continuous on an open
`Ux ⊆ E_{u₀}` there are an open `N ∋ (0, κ₀)` and the open set
`U = {(a, x) | |a| < 1/2, x ∈ Ux, (a, v x) ∈ N}` (containing `(0, x)` whenever `x ∈ Ux` and
`(0, v x) ∈ N`) on which `P` is sc-smooth, with `|a′| < 1/2`, `a′ ≠ 0` for `a ≠ 0` and
`c(a′) = Λ̃(c(a), Z(v x)) c(a)`. -/
theorem p1nex_par_ev (hz0 : z₀ ≠ 0) (hD' : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    {Z : E2 → ℂ} (hZ : ContDiff ℝ ∞ Z) (hZκ : Z κ₀ = z₀) {Ux : Set (EU 0)} (hUx : IsOpen Ux)
    {v : EU 0 → E2} (hvc : ContinuousOn v Ux) (hvs : IsScSmooth (F := ScBanach.const E2) Ux v) :
    ∃ N : Set (ℂ × E2), IsOpen N ∧ ((0 : ℂ), κ₀) ∈ N ∧
      IsOpen {p : ((ScBanach.const ℂ).prod EU) 0 | p.1 ∈ p1ndtBall ∧ p.2 ∈ Ux ∧ (p.1, v p.2) ∈ N} ∧
      IsScSmooth (F := ScBanach.const (ℂ × E2))
        {p : ((ScBanach.const ℂ).prod EU) 0 | p.1 ∈ p1ndtBall ∧ p.2 ∈ Ux ∧ (p.1, v p.2) ∈ N}
        (p1nexPar Z v) ∧
      ContinuousOn (p1nexPar Z v)
        {p : ((ScBanach.const ℂ).prod EU) 0 | p.1 ∈ p1ndtBall ∧ p.2 ∈ Ux ∧ (p.1, v p.2) ∈ N} ∧
      ∀ p : ((ScBanach.const ℂ).prod EU) 0, (p.1, v p.2) ∈ N →
        ‖(p1nexPar Z v p).1‖ < 1 / 2 ∧ (p.1 ≠ 0 → (p1nexPar Z v p).1 ≠ 0) ∧
        sdnl_cZ (p1nexPar Z v p).1 = p1ncLfCt (sdnl_cZ p.1) (Z (v p.2)) * sdnl_cZ p.1 := by
  obtain ⟨N, hNo, hN0, hNs, hNp⟩ := p1nex_parF_ev hz0 hD' hl hZ hZκ
  set U : Set (((ScBanach.const ℂ).prod EU) 0) :=
    {p | p.1 ∈ p1ndtBall ∧ p.2 ∈ Ux ∧ (p.1, v p.2) ∈ N} with hUdef
  -- `U` is open
  have hUo : IsOpen U := by
    have h1 : IsOpen {p : ((ScBanach.const ℂ).prod EU) 0 | p.1 ∈ p1ndtBall ∧ p.2 ∈ Ux} :=
      (p1ndt_isOpen_ball.preimage continuous_fst).inter (hUx.preimage continuous_snd)
    have hc : ContinuousOn (fun p : ((ScBanach.const ℂ).prod EU) 0 => (p.1, v p.2))
        {p : ((ScBanach.const ℂ).prod EU) 0 | p.1 ∈ p1ndtBall ∧ p.2 ∈ Ux} :=
      continuousOn_fst.prodMk (hvc.comp continuousOn_snd fun p hp => hp.2)
    have := hc.isOpen_inter_preimage h1 hNo
    convert this using 1
    ext p
    simp only [hUdef, mem_setOf_eq, mem_inter_iff, mem_preimage]
    tauto
  have hUd : IsScDomain _ U := p1nsi_isScDomain hUo
  -- the pair `(a, v x)` is sc-smooth
  have hfst : IsScSmooth (F := ScBanach.const ℂ) U
      (fun p : ((ScBanach.const ℂ).prod EU) 0 => p.1) :=
    (ScBanach.prodFstOp (ScBanach.const ℂ) EU).isScSmooth hUd
  have hsnd : IsScSmooth U (fun p : ((ScBanach.const ℂ).prod EU) 0 => p.2) :=
    (ScBanach.prodSndOp (ScBanach.const ℂ) EU).isScSmooth hUd
  have hUx' : IsScDomain EU Ux := p1nsi_isScDomain hUx
  have hv' : IsScSmooth (F := ScBanach.const E2) U
      (fun p : ((ScBanach.const ℂ).prod EU) 0 => v p.2) :=
    hvs.comp hUd hUx' hsnd fun p hp => hp.2.1
  have hpair : IsScSmooth (F := (ScBanach.const ℂ).prod (ScBanach.const E2)) U
      (fun p : ((ScBanach.const ℂ).prod EU) 0 => (p.1, v p.2)) := hfst.scPair hUd hv'
  have hNd : IsScDomain ((ScBanach.const ℂ).prod (ScBanach.const E2)) N := p1nsi_isScDomain hNo
  have hF : IsScSmooth (E := (ScBanach.const ℂ).prod (ScBanach.const E2))
      (F := ScBanach.const (ℂ × E2)) N (p1nexParF Z) :=
    IsScSmooth.of_contDiffOn_finiteDimensional hNd hNs
  have hc := hF.comp hUd hNd hpair fun p hp => hp.2.2
  have hcc : ContinuousOn (fun p : ((ScBanach.const ℂ).prod EU) 0 => (p.1, v p.2)) U :=
    continuousOn_fst.prodMk (hvc.comp continuousOn_snd fun p hp => hp.2.1)
  refine ⟨N, hNo, hN0, hUo, ?_, ?_, fun p hp => ?_⟩
  · rw [p1nexPar_eq]
    exact hc
  · rw [p1nexPar_eq]
    exact hNs.continuousOn.comp hcc fun p hp => hp.2.2
  · obtain ⟨h1, h2, h3⟩ := hNp (p.1, v p.2) hp
    exact ⟨h1, h2, h3⟩

end Par

/-! ## 5. The neck part of the lift -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hG : ContDiff ℝ ∞ G) {β β' : ℝ → ℝ} (hβ : IsCutoff β)
  (hβ' : IsCutoff β') (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hD : P1NDense hA δ h0 hmono) {κ D : ℝ} (hW : P1ndtWt δ κ D) (b : (p1ndtD2 δ h0 hmono) 0)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The neck part of the lift is sc-smooth across `a = 0`.**  Let `z₀` satisfy the
non-degeneracy conditions at `c = 0`, `Z` be `C^∞` with `Z(κ₀) = z₀`, and `v` be continuous and
sc-smooth on an open `Ux ⊆ E_{u₀}`.  Then there are the inverse neck data `h` (`p1nexIB`) and
`ρ_v > 0` such that for every large `h₁` there are `ε > 0`, hypotheses `H` of the inverse neck
data on `V = B(κ₀, ρ_v)`, and an open `U ⊆ {|a| < 1/2} × E_{u₀}` containing every `(0, x)` with
`x ∈ Ux`, `‖v x − κ₀‖ < ρ_v`, on which `P = p1nexPar Z v` takes values in the domain of the data
and the neck part `(a, x) ↦ Φ(P(a, x), [Ξ(a, NB(ι x) + b)]_k)`, `Φ = h257_Φ (p1ncLfData H)`, is
sc-smooth. -/
theorem p1nex_neck_lift (hδ : 0 < δ 0) (hb : b ∈ (p1ndtD2 δ h0 hmono).smooth) {z₀ : ℂ}
    (hz0 : z₀ ≠ 0) (hD' : p1ncLfDen 0 z₀ ≠ 0) (hl : p1ncLfLam 0 z₀ ≠ 0)
    (hslit : p1ncLfLam 0 z₀ ∈ Complex.slitPlane) {Z : E2 → ℂ} (hZ : ContDiff ℝ ∞ Z) {κ₀ : E2}
    (hZκ : Z κ₀ = z₀) {Ux : Set (EU 0)} (hUx : IsOpen Ux) {v : EU 0 → E2}
    (hvc : ContinuousOn v Ux) (hvs : IsScSmooth (F := ScBanach.const E2) Ux v) :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB z₀ h ρ ∧ ∃ ρv > 0, ∃ M, 0 ≤ M ∧ ∃ h₀, 1 ≤ h₀ ∧
      ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε (ball κ₀ ρv) h₁ (p1nexB h Z) (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSp h) Z)
          (p1ncLfKc z₀ ρ (p1nexSm h) Z) M,
        ∃ U : Set (((ScBanach.const ℂ).prod EU) 0), IsOpen U ∧ U ⊆ p1nexDomE hA δ h0 hmono hD ∧
          (∀ x ∈ Ux, ‖v x - κ₀‖ < ρv → ((0 : ℂ), x) ∈ U) ∧
          (∀ p ∈ U, p.2 ∈ Ux ∧ p1nexPar Z v p ∈ (p1ncLfData H).dom) ∧
          ∀ k : Fin 2, IsScSmooth U
            (p1nexNkE hA hG hβ δ h0 hmono hD hW b
              (h257_Φ δ h0 hmono hβ hβ' (p1ncLfData H)) (p1nexPar Z v) k) := by
  obtain ⟨h, ρ, hρ, hIB⟩ := p1nex_inv_ball hz0 hD' hl hslit
  obtain ⟨M, hM, δ', hδ', h₀, hh₀, hall⟩ :=
    p1nex_theorem_2_57 δ h0 hmono hβ hβ' hδ hρ hIB hZ (isCompact_closedBall κ₀ 1)
  obtain ⟨N, hNo, hN0, hU₀o, hPs, hPc, -⟩ :=
    p1nex_par_ev hA δ h0 hmono hD hz0 hD' hl hZ hZκ hUx hvc hvs
  -- the radius `ρ_v`
  obtain ⟨r₁, hr₁, hr₁N⟩ := Metric.isOpen_iff.1 hNo _ hN0
  have hZc : ContinuousAt Z κ₀ := hZ.continuous.continuousAt
  obtain ⟨r₂, hr₂, hr₂Z⟩ := Metric.continuousAt_iff.1 hZc δ' hδ'
  set ρv : ℝ := min 1 (min r₁ r₂) with hρv
  have hρv0 : 0 < ρv := lt_min one_pos (lt_min hr₁ hr₂)
  have hVK : ball κ₀ ρv ⊆ closedBall κ₀ 1 :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  have hZV : ∀ w ∈ ball κ₀ ρv, ‖Z w - z₀‖ < δ' := fun w hw => by
    rw [← hZκ, ← dist_eq_norm]
    exact hr₂Z (lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_right _ _)))
  have hNV : ∀ w ∈ ball κ₀ ρv, ((0 : ℂ), w) ∈ N := fun w hw => by
    apply hr₁N
    rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨h, ρ, hρ, hIB, ρv, hρv0, M, hM, h₀, hh₀, fun h₁ hh => ?_⟩
  obtain ⟨ε, hε, H, O, hO, hOd, hV0, hΦ⟩ := hall _ isOpen_ball hVK hZV h₁ hh
  set U₀ : Set (((ScBanach.const ℂ).prod EU) 0) :=
    {p | p.1 ∈ p1ndtBall ∧ p.2 ∈ Ux ∧ (p.1, v p.2) ∈ N} with hU₀
  set U : Set (((ScBanach.const ℂ).prod EU) 0) := U₀ ∩ p1nexPar Z v ⁻¹' O with hUdef
  have hUo : IsOpen U := hPc.isOpen_inter_preimage hU₀o hO
  have hUd : IsScDomain _ U := p1nsi_isScDomain hUo
  have hUs : U ⊆ p1nexDomE hA δ h0 hmono hD := fun p hp => hp.1.1
  have hPU : IsScSmooth (F := ScBanach.const (ℂ × E2)) U (p1nexPar Z v) :=
    hPs.of_subset hUd inter_subset_left
  refine ⟨ε, hε, H, U, hUo, hUs, fun x hx hxv => ?_, fun p hp => ⟨hp.1.2.1, hOd hp.2⟩, fun k =>
    p1nex_isScSmooth_NkE hA hG hβ δ h0 hmono hD hW b hb hUd hUs hO hΦ hPU (fun p hp => hp.2) k⟩
  have hxV : v x ∈ ball κ₀ ρv := by rw [mem_ball, dist_eq_norm]; exact hxv
  refine ⟨⟨?_, hx, hNV _ hxV⟩, ?_⟩
  · show ((0 : ℂ), x).1 ∈ p1ndtBall
    change ‖ContinuousLinearMap.id ℝ ℂ 0‖ < 1 / 2
    norm_num
  · show p1nexPar Z v ((0 : ℂ), x) ∈ O
    rw [p1nexPar_zero]
    exact hV0 _ hxV

end Lift

/-! ## 6. Witness -/

/-- **The hypotheses of `p1nex_neck_lift` are satisfiable**: the nodal weights, the Möbius change
for `c′ = c`, the standard cut-offs, `b = 0`, `z₀ = i`, `Z = i` and `v = 0 = κ₀` on
`Ux = E_{u₀}` (for any atlas with standard necks and dense smooth sections, e.g.
`GWMemoir.p1n_exists_atlas`, `GWMemoir.p1n_dense`). -/
theorem p1nex_neck_lift_witness (c : p1Conf3)
    {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
    (hD : P1NDense hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1) :
    ∃ h : ℂ × ℂ → ℂ, ∃ ρ > 0, p1nexIB Complex.I h ρ ∧ ∃ ρv > 0, ∃ M, 0 ≤ M ∧ ∃ h₀, 1 ≤ h₀ ∧
      ∀ h₁, h₀ ≤ h₁ → ∃ ε > 0,
      ∃ H : p1ncLfHyp ε (ball (0 : E2) ρv) h₁ (p1nexB h (fun _ : E2 => Complex.I))
          (p1ncLfKc Complex.I ρ (p1nexK1 h) (fun _ : E2 => Complex.I))
          (p1ncLfKc Complex.I ρ (p1nexK2 h) (fun _ : E2 => Complex.I))
          (p1ncLfKc Complex.I ρ (p1nexSp h) (fun _ : E2 => Complex.I))
          (p1ncLfKc Complex.I ρ (p1nexSm h) (fun _ : E2 => Complex.I)) M,
        ∃ U : Set (((ScBanach.const ℂ).prod
            (p1NEuSc hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD)) 0),
          IsOpen U ∧ (∀ x, ((0 : ℂ), x) ∈ U) ∧
          ∀ k : Fin 2, IsScSmooth U
            (p1nexNkE hA (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
              isCutoff_stdCutoff nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD
              p1ndtWt_nodeWeights 0
              (h257_Φ nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 isCutoff_stdCutoff
                isCutoff_stdCutoff (p1ncLfData H))
              (p1nexPar (fun _ : E2 => Complex.I) (fun _ => (0 : E2))) k) := by
  have hδ0 : 0 < nodeWeights 0 := nodeWeights_spec.1
  obtain ⟨hz0, hD', hl, hs⟩ := p1nc_lf_G_witness
  set EU := p1NEuSc hA nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 hD
  have hUd : IsScDomain EU univ := isScDomain_univ _
  have hvs : IsScSmooth (F := ScBanach.const E2) (univ : Set (EU 0)) fun _ => (0 : E2) :=
    isScSmooth_const_of_mem_smooth hUd
      ((ScScale.mem_smooth_iff _).2 fun m => ⟨0, ScBanach.const_toBase _ m 0⟩)
  obtain ⟨h, ρ, hρ, hIB, ρv, hρv, M, hM, h₀, hh₀, hall⟩ :=
    p1nex_neck_lift hA (contDiff_p1nexGm (p1nex_mobG_witness c).1 (p1nex_mobG_witness c).2)
      isCutoff_stdCutoff isCutoff_stdCutoff nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 hD p1ndtWt_nodeWeights 0 hδ0
      ((p1ndtD2 nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1).mem_smooth_iff.2
        fun _ => ⟨0, map_zero _⟩) hz0 hD' hl hs (Z := fun _ : E2 => Complex.I) contDiff_const
      (κ₀ := 0) rfl isOpen_univ continuousOn_const hvs
  refine ⟨h, ρ, hρ, hIB, ρv, hρv, M, hM, h₀, hh₀, fun h₁ hh => ?_⟩
  obtain ⟨ε, hε, H, U, hUo, -, hU0, -, hsm⟩ := hall h₁ hh
  exact ⟨ε, hε, H, U, hUo, fun x => hU0 x (mem_univ x) (by simpa using hρv), hsm⟩

end GWMemoir
