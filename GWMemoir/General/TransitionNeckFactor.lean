import GWMemoir.General.TransitionNeckMap

/-!
# Families of maps between glued surfaces in the coordinates of the necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13, Lemma 3.17 and Appendix 5.1.
Let `g_t : S_{c(t)} → S'_{c'(t)}` be a family of maps between glued surfaces, `x` a nodal point of `S` with
`c_x(t₀) = 0` and `y` a nodal point of `S'`.

* `NeckFactorAt`: in the coordinates of the necks at `x` and `y` the maps `g_t` are given by
  `z ↦ z exp(A(θ(t)) + U(θ(t), z, c_x(t)/z))`, and `c'_y(t) = c_x(t) exp(B(θ(t)))`, with smooth functions `A`, `B`, `U`
  of finitely many parameters `θ(t)`;
* `NeckFactorAt.comp_map`, `NeckFactorAt.change`: maps into the parameters, and change of the parameters;
* **`NeckFactorAt.comp`**: the composition of two such families is of this form;
* **`NeckFactorAt.exists_polar`**: in polar coordinates the maps `g_t` satisfy the hypotheses of Theorem 5.1;
* **`IsoFamilyAt.neckFactorAt`**: core-smooth families of isomorphisms are of this form.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure

variable {m n k : ℕ} {X : NodalSurface m} {Y : NodalSurface n} {Z : NodalSurface k} {𝒟 : SmallDiskStructure X}
  {𝒟' : SmallDiskStructure Y} {𝒟'' : SmallDiskStructure Z} {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
  {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- The image of the coordinate `z` for the functions `A`, `U` and the gluing constant `c`. -/
def neckFactor (A : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (w : W) (c z : ℂ) : ℂ := z * Complex.exp (A w + U (w, (z, c / z)))

variable (𝒟 𝒟') in
/-- **The family `g_t : S_{c(t)} → S'_{c'(t)}` in the necks at `x` and `y`**, for `t` near `t₀`, where `c_x(t₀) = 0`: in
the coordinates `z`, for `|z| < ρ` and `|c_x(t)/z| < ρ`, it is `z ↦ z exp(A(θ(t)) + U(θ(t), z, c_x(t)/z))`, and
`c'_y(t) = c_x(t) exp(B(θ(t)))`; the functions `A`, `B`, `U` are smooth and `U(w, 0, 0) = 0`. -/
def NeckFactorAt (θ : T → W) (c : T → PlumbingPar X) (c' : T → PlumbingPar Y)
    (g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)) (t₀ : T) (x : nodalPts X) (y : nodalPts Y) : Prop :=
  ∃ (A B : W → ℂ) (U : W × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ A w) ∧
    (∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ B w) ∧ (∀ᶠ z in 𝓝 (θ t₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) ∧
    (∀ w, U (w, 0) = 0) ∧ (c t₀).at' x = 0 ∧ ∀ᶠ t in 𝓝 t₀,
      (c' t).at' y = (c t).at' x * Complex.exp (B (θ t)) ∧
      ∀ z : ℂ, ‖z‖ < ρ → ((c t).at' x ≠ 0 → ‖(c t).at' x‖ / ρ < ‖z‖) → 𝒟.pt x z ∈ 𝒟.dom (c t) ∧
        ‖neckFactor A U (θ t) ((c t).at' x) z‖ < 1 ∧
        𝒟'.pt y (neckFactor A U (θ t) ((c t).at' x) z) ∈ 𝒟'.dom (c' t) ∧
        g t (𝒟.proj (c t) (𝒟.pt x z)) = 𝒟'.proj (c' t) (𝒟'.pt y (neckFactor A U (θ t) ((c t).at' x) z))

namespace NeckFactorAt

variable {θ : T → W} {c : T → PlumbingPar X} {c' : T → PlumbingPar Y} {c'' : T → PlumbingPar Z}
  {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {t₀ : T} {x : nodalPts X} {y : nodalPts Y} {z : nodalPts Z}

lemma at_eq (h : NeckFactorAt 𝒟 𝒟' θ c c' g t₀ x y) : (c t₀).at' x = 0 := by
  obtain ⟨A, B, U, ρ, -, -, -, -, -, -, h, -⟩ := h; exact h

lemma at_eq' (h : NeckFactorAt 𝒟 𝒟' θ c c' g t₀ x y) : (c' t₀).at' y = 0 := by
  obtain ⟨A, B, U, ρ, -, -, -, -, -, -, h0, h⟩ := h
  rw [h.self_of_nhds.1, h0, zero_mul]

/-- The nodal point `x` is mapped to `y`. -/
lemma node (h : NeckFactorAt 𝒟 𝒟' θ c c' g t₀ x y) : g t₀ (𝒟.proj (c t₀) x.1) = 𝒟'.proj (c' t₀) y.1 := by
  obtain ⟨A, B, U, ρ, hρ, -, -, -, -, -, h0, h⟩ := h
  have := (h.self_of_nhds.2 0 (by simpa using hρ) fun h1 => absurd h0 h1).2.2.2
  simpa [neckFactor] using this

/-- After a map into the parameters. -/
theorem comp_map {r : T' → T} {t₁ : T'} (h : NeckFactorAt 𝒟 𝒟' θ c c' g (r t₁) x y) (hr : ContinuousAt r t₁) :
    NeckFactorAt 𝒟 𝒟' (fun t => θ (r t)) (fun t => c (r t)) (fun t => c' (r t)) (fun t => g (r t)) t₁ x y := by
  obtain ⟨A, B, U, ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨A, B, U, ρ, h1, h2, h3, h4, h5, h6, h7, hr.eventually h8⟩

/-- Change of the finitely many parameters by a smooth map. -/
theorem change {θ' : T → W'} {π : W' → W} (hπ : ContDiff ℝ ∞ π) (hθ : ∀ t, θ t = π (θ' t))
    (h : NeckFactorAt 𝒟 𝒟' θ c c' g t₀ x y) : NeckFactorAt 𝒟 𝒟' θ' c c' g t₀ x y := by
  obtain rfl : θ = fun t => π (θ' t) := funext hθ
  obtain ⟨A, B, U, ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hc : ContinuousAt (fun z : W' × (ℂ × ℂ) => (π z.1, z.2)) (θ' t₀, 0) :=
    ((hπ.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact ⟨fun w => A (π w), fun w => B (π w), fun z => U (π z.1, z.2), ρ, h1, h2,
    (hπ.continuous.continuousAt.eventually h3).mono fun w hw => hw.comp w hπ.contDiffAt,
    (hπ.continuous.continuousAt.eventually h4).mono fun w hw => hw.comp w hπ.contDiffAt,
    (hc.eventually h5).mono fun z hz => ContDiffAt.comp z (g := U) hz
      ((hπ.comp contDiff_fst).prodMk contDiff_snd).contDiffAt,
    fun w => h6 _, h7, h8⟩

/-- A family with the same values on the surfaces near `t₀`. -/
theorem congr {c₁ : T → PlumbingPar X} {c₁' : T → PlumbingPar Y} {g₁ : ∀ t, 𝒟.Glued (c₁ t) → 𝒟'.Glued (c₁' t)}
    (h : NeckFactorAt 𝒟 𝒟' θ c c' g t₀ x y) (hc : ∀ᶠ t in 𝓝 t₀, c₁ t = c t) (hc' : ∀ᶠ t in 𝓝 t₀, c₁' t = c' t)
    (hg : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ 𝒟.dom (c t), ∀ q ∈ 𝒟'.dom (c' t), g t (𝒟.proj (c t) p) = 𝒟'.proj (c' t) q →
      g₁ t (𝒟.proj (c₁ t) p) = 𝒟'.proj (c₁' t) q) : NeckFactorAt 𝒟 𝒟' θ c₁ c₁' g₁ t₀ x y := by
  obtain ⟨A, B, U, ρ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨A, B, U, ρ, h1, h2, h3, h4, h5, h6, by rw [hc.self_of_nhds]; exact h7, ?_⟩
  filter_upwards [h8, hc, hc', hg] with t a1 a2 a3 a4
  have e1 : (c₁ t).at' x = (c t).at' x := by rw [a2]
  have e2 : (c₁' t).at' y = (c' t).at' y := by rw [a3]
  rw [e1, e2]
  refine ⟨a1.1, fun z hz hz' => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := a1.2 z hz hz'
  exact ⟨by rw [a2]; exact b1, b2, by rw [a3]; exact b3, a4 _ b1 _ b3 b4⟩

end NeckFactorAt

/-! ## 2. The composition -/

/-- **The composition of two families** `φ_t : S_{c(t)} → S'_{c'(t)}` and `φ'_t : S'_{c₂(t)} → S''_{c''(t)}` with
`c₂(t) = c'(t)`; the composition `χ_t` is described by representatives. -/
theorem NeckFactorAt.comp {θ : T → W} {θ' : T → W'} {c : T → PlumbingPar X} {c' c₂ : T → PlumbingPar Y}
    {c'' : T → PlumbingPar Z} {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {g' : ∀ t, 𝒟'.Glued (c₂ t) → 𝒟''.Glued (c'' t)}
    {t₀ : T} {x : nodalPts X} {y : nodalPts Y} {z : nodalPts Z} (h : NeckFactorAt 𝒟 𝒟' θ c c' g t₀ x y)
    (h' : NeckFactorAt 𝒟' 𝒟'' θ' c₂ c'' g' t₀ y z) (hθ : ContinuousAt θ t₀) (hθ' : ContinuousAt θ' t₀)
    {χ : ∀ t, 𝒟.Glued (c t) → 𝒟''.Glued (c'' t)} (hc : ∀ᶠ t in 𝓝 t₀, c₂ t = c' t)
    (hχ : ∀ᶠ t in 𝓝 t₀, ∀ p ∈ 𝒟.dom (c t), ∀ p' ∈ 𝒟'.dom (c' t), ∀ p'' ∈ 𝒟''.dom (c'' t),
      g t (𝒟.proj (c t) p) = 𝒟'.proj (c' t) p' → g' t (𝒟'.proj (c₂ t) p') = 𝒟''.proj (c'' t) p'' →
        χ t (𝒟.proj (c t) p) = 𝒟''.proj (c'' t) p'') :
    NeckFactorAt 𝒟 𝒟'' (fun t => (θ t, θ' t)) c c'' χ t₀ x z := by
  obtain ⟨A, B, U, ρ, hρ, hρ1, hA, hB, hU, hU0, h0, he⟩ := h
  obtain ⟨A', B', U', ρ', hρ', hρ1', hA', hB', hU', hU0', h0', he'⟩ := h'
  -- the coordinates `(v, c'/v)` of the image
  let V : (W × W') × (ℂ × ℂ) → W' × (ℂ × ℂ) := fun p => (p.1.2,
    (p.2.1 * Complex.exp (A p.1.1 + U (p.1.1, p.2)),
      p.2.2 * Complex.exp (B p.1.1 - A p.1.1 - U (p.1.1, p.2))))
  have hV0 : ∀ w, V (w, 0) = (w.2, 0) := fun w => by simp [V]
  have t1 : Tendsto (fun p : (W × W') × (ℂ × ℂ) => p.1.1) (𝓝 ((θ t₀, θ' t₀), 0)) (𝓝 (θ t₀)) :=
    (continuous_fst.comp continuous_fst).continuousAt
  have t2 : Tendsto (fun p : (W × W') × (ℂ × ℂ) => (p.1.1, p.2)) (𝓝 ((θ t₀, θ' t₀), 0)) (𝓝 (θ t₀, 0)) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  have hVs : ∀ᶠ p in 𝓝 ((θ t₀, θ' t₀), (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ V p := by
    filter_upwards [t1.eventually hA, t1.eventually hB, t2.eventually hU] with p a1 a2 a3
    have b1 : ContDiffAt ℝ ∞ (fun p : (W × W') × (ℂ × ℂ) => A p.1.1) p :=
      ContDiffAt.comp p (g := A) a1 (contDiff_fst.comp contDiff_fst).contDiffAt
    have b2 : ContDiffAt ℝ ∞ (fun p : (W × W') × (ℂ × ℂ) => B p.1.1) p :=
      ContDiffAt.comp p (g := B) a2 (contDiff_fst.comp contDiff_fst).contDiffAt
    have b3 : ContDiffAt ℝ ∞ (fun p : (W × W') × (ℂ × ℂ) => U (p.1.1, p.2)) p :=
      ContDiffAt.comp p (g := U) a3 ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
    exact (contDiff_snd.comp contDiff_fst).contDiffAt.prodMk
      (((contDiff_fst.comp contDiff_snd).contDiffAt.mul (hexp.contDiffAt.comp p (b1.add b3))).prodMk
        ((contDiff_snd.comp contDiff_snd).contDiffAt.mul (hexp.contDiffAt.comp p ((b2.sub b1).sub b3))))
  have hVc : Tendsto V (𝓝 ((θ t₀, θ' t₀), 0)) (𝓝 (θ' t₀, 0)) := by
    have := hVs.self_of_nhds.continuousAt.tendsto; rwa [hV0] at this
  -- the radius
  have hsm : ∀ᶠ p in 𝓝 ((θ t₀, θ' t₀), (0 : ℂ × ℂ)), ‖(V p).2.1‖ < ρ' ∧ ‖(V p).2.2‖ < ρ' := by
    have c1 : Tendsto (fun p => ‖(V p).2.1‖) (𝓝 ((θ t₀, θ' t₀), 0)) (𝓝 0) := by
      simpa using ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hVc).norm
    have c2 : Tendsto (fun p => ‖(V p).2.2‖) (𝓝 ((θ t₀, θ' t₀), 0)) (𝓝 0) := by
      simpa using ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hVc).norm
    exact (c1.eventually (gt_mem_nhds hρ')).and (c2.eventually (gt_mem_nhds hρ'))
  rw [nhds_prod_eq, eventually_prod_iff] at hsm
  obtain ⟨pa, hpa, pb, hpb, hsm⟩ := hsm
  obtain ⟨ρ₁, hρ₁, hb⟩ := Metric.eventually_nhds_iff.1 hpb
  have hθθ : ContinuousAt (fun t => (θ t, θ' t)) t₀ := hθ.prodMk hθ'
  refine ⟨fun w => A w.1 + A' w.2, fun w => B w.1 + B' w.2, fun p => U (p.1.1, p.2) + U' (V p), min ρ ρ₁,
    lt_min hρ hρ₁, (min_le_left _ _).trans_lt hρ1, ?_, ?_, ?_, fun w => by
      change U (w.1, 0) + U' (V (w, 0)) = 0
      rw [hV0, hU0, hU0', add_zero], h0, ?_⟩
  · filter_upwards [(continuous_fst.continuousAt (x := (θ t₀, θ' t₀))).eventually hA,
      (continuous_snd.continuousAt (x := (θ t₀, θ' t₀))).eventually hA'] with w a1 a2
    exact (ContDiffAt.comp w (g := A) a1 contDiffAt_fst).add (ContDiffAt.comp w (g := A') a2 contDiffAt_snd)
  · filter_upwards [(continuous_fst.continuousAt (x := (θ t₀, θ' t₀))).eventually hB,
      (continuous_snd.continuousAt (x := (θ t₀, θ' t₀))).eventually hB'] with w a1 a2
    exact (ContDiffAt.comp w (g := B) a1 contDiffAt_fst).add (ContDiffAt.comp w (g := B') a2 contDiffAt_snd)
  · filter_upwards [t2.eventually hU, hVs, hVc.eventually hU'] with p a1 a2 a3
    exact (ContDiffAt.comp p (g := U) a1 ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt).add
      (ContDiffAt.comp p (g := U') a3 a2)
  · filter_upwards [he, he', hθθ.eventually hpa, hc, hχ] with t a1 a2' a3 a4 a5
    have hy : (c₂ t).at' y = (c' t).at' y := by rw [a4]
    have a2 := a2'
    rw [hy] at a2
    refine ⟨by rw [a2.1, a1.1, Complex.exp_add]; ring, fun ζ hζ hζ' => ?_⟩
    have hζρ : ‖ζ‖ < ρ := hζ.trans_le (min_le_left _ _)
    have hζ1 : ‖ζ‖ < ρ₁ := hζ.trans_le (min_le_right _ _)
    have hm : 0 < min ρ ρ₁ := lt_min hρ hρ₁
    have key : (c t).at' x ≠ 0 → ζ ≠ 0 := fun h => norm_pos_iff.1 ((by positivity : (0:ℝ) ≤ _).trans_lt (hζ' h))
    have hq : ‖(c t).at' x / ζ‖ < min ρ ρ₁ := by
      by_cases h : (c t).at' x = 0
      · rw [h, zero_div, norm_zero]; exact hm
      · rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 (key h)), mul_comm]
        exact (div_lt_iff₀ hm).1 (hζ' h)
    obtain ⟨b1, b2, b3, b4⟩ := a1.2 ζ hζρ fun h => by
      rw [div_lt_iff₀ hρ, mul_comm, ← div_lt_iff₀ (norm_pos_iff.2 (key h)), ← norm_div]
      exact hq.trans_le (min_le_left _ _)
    set v := neckFactor A U (θ t) ((c t).at' x) ζ with hv
    have hVv : V ((θ t, θ' t), (ζ, (c t).at' x / ζ)) = (θ' t, (v, (c' t).at' y / v)) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change (c t).at' x / ζ * Complex.exp (B (θ t) - A (θ t) - U (θ t, (ζ, (c t).at' x / ζ))) = _
      by_cases h : (c t).at' x = 0
      · rw [a1.1, h]; simp
      · have hz := key h
        have e1 := Complex.exp_ne_zero (A (θ t) + U (θ t, (ζ, (c t).at' x / ζ)))
        rw [a1.1, hv, neckFactor, sub_sub, Complex.exp_sub]
        field_simp
    obtain ⟨d1, d2⟩ := hsm a3 (hb (y := (ζ, (c t).at' x / ζ)) (by
      rw [dist_zero_right, Prod.norm_def]; exact max_lt hζ1 (hq.trans_le (min_le_right _ _))))
    rw [hVv] at d1 d2
    have hvn : neckFactor A' U' (θ' t) ((c' t).at' y) v = neckFactor (fun w : W × W' => A w.1 + A' w.2)
        (fun p => U (p.1.1, p.2) + U' (V p)) (θ t, θ' t) ((c t).at' x) ζ := by
      simp only [neckFactor]
      rw [hVv]
      nth_rewrite 1 [hv]
      rw [neckFactor, mul_assoc, ← Complex.exp_add]
      congr 2; ring
    obtain ⟨e1, e2, e3, e4⟩ := a2.2 v d1 fun h => by
      have hc : (c t).at' x ≠ 0 := fun h1 => h (by rw [a1.1, h1, zero_mul])
      have hv0 : v ≠ 0 := mul_ne_zero (key hc) (Complex.exp_ne_zero _)
      rw [div_lt_iff₀ hρ', mul_comm, ← div_lt_iff₀ (norm_pos_iff.2 hv0), ← norm_div]
      exact d2
    rw [hvn] at e2 e3 e4
    exact ⟨b1, e2, e3, a5 _ b1 _ b3 _ e3 b4 e4⟩

/-! ## 3. Polar coordinates -/

/-- **The hypotheses of Theorem 5.1**: let `c_x(t) = c(a(θ(t)))` with a smooth gluing parameter `a`, and
`c'_y(t) = c(b(t))`.  In the polar coordinates of the necks at `x` and `y` the maps `g_t` are
`(s, t) ↦ Ψ(θ, (s, t))` for `s > S₀` and, on glued necks, `s < R(a)/2 + Δ`; here `Ψ` satisfies the hypotheses of
Theorem 5.1, and the first coordinate of `Ψ` is at most `R(b)/2 + M`. -/
theorem NeckFactorAt.exists_polar [FiniteDimensional ℝ W] {θ : T → W} {c : T → PlumbingPar X}
    {c' : T → PlumbingPar Y} {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {t₀ : T} {x : nodalPts X} {y : nodalPts Y}
    (h : NeckFactorAt 𝒟 𝒟' θ c c' g t₀ x y) (hθ : ContinuousAt θ t₀) {a : W → ℂ} {b : T → ℂ}
    (ha : ∀ᶠ w in 𝓝 (θ t₀), ContDiffAt ℝ ∞ a w) (hca : ∀ᶠ t in 𝓝 t₀, (c t).at' x = gluingConst (a (θ t)))
    (hcb : ∀ᶠ t in 𝓝 t₀, (c' t).at' y = gluingConst (b t)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ (O : Set W) (Ψ : W × (ℝ × ℝ) → ℝ × ℝ) (M : ℕ) (S₀ : ℝ), 0 < S₀ ∧ θ t₀ ∈ O ∧ Comp51.c51_MapHyp O Ψ ∧
      ∀ᶠ t in 𝓝 t₀, ∀ p : ℝ × ℝ, S₀ < p.1 → ((c t).at' x ≠ 0 → p.1 < Neck.glLength (a (θ t)) / 2 + Δ) →
        𝒟.pos x p ∈ 𝒟.dom (c t) ∧ 0 < (Ψ (θ t, p)).1 ∧
        ((c' t).at' y ≠ 0 → (Ψ (θ t, p)).1 ≤ Neck.glLength (b t) / 2 + M) ∧
        𝒟'.pos y (Ψ (θ t, p)) ∈ 𝒟'.dom (c' t) ∧
        𝒟'.proj (c' t) (𝒟'.pos y (Ψ (θ t, p))) = g t (𝒟.proj (c t) (𝒟.pos x p)) := by
  obtain ⟨A, B, U, ρ, hρ, hρ1, hA, hB, hU, hU0, h0, hF⟩ := h
  have ha0 : a (θ t₀) = 0 := by
    have := hca.self_of_nhds; rw [h0] at this; exact gluingConst_eq_zero_iff.1 this.symm
  have hpi := Real.pi_pos
  have hBc : ∀ᶠ w in 𝓝 (θ t₀), ‖B w‖ < ‖B (θ t₀)‖ + 1 :=
    hB.self_of_nhds.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨d, hd, hS⟩ := exists_normalForm ha ha0 hA hU (Eventually.of_forall hU0) hΔ (ρ := ρ / 2) (by positivity) hBc
  obtain ⟨S, hS1, η, hη, r, hsub, hNF, hr⟩ := hS 1
  have hdc : ∀ᶠ w in 𝓝 (θ t₀), ‖d w‖ < ‖d (θ t₀)‖ + 1 :=
    hd.continuous.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  set M₀ : ℝ := (‖B (θ t₀)‖ + 1) / (2 * Real.pi) with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  obtain ⟨M, hM⟩ := exists_nat_ge (Δ + M₀ + (‖d (θ t₀)‖ + 1) + 1)
  refine ⟨ball (θ t₀) η, Comp51.c51_nf d r, M, S, by linarith, mem_ball_self hη, hNF.mapHyp, ?_⟩
  filter_upwards [hF, hca, hcb, hθ.eventually (ball_mem_nhds _ hη), hθ.eventually hdc] with t a1 a2 a3 a4 a5 p hp1 hp2
  obtain ⟨hr1, hr2⟩ := hr _ a4
  have hab : (c t).at' x ≠ 0 ↔ a (θ t) ≠ 0 := by rw [a2, Ne, gluingConst_eq_zero_iff]
  obtain ⟨b1, b2, b3⟩ := hr2 p hp1.le fun h => (hp2 (hab.2 h)).le
  have hz0 : 0 < ‖expPolar p‖ := norm_pos_iff.2 (expPolar_ne_zero' _)
  obtain ⟨c1, c2, c3, c4⟩ := a1.2 (expPolar p) (b1.trans_lt (by linarith)) fun _ => by
    rw [norm_div, div_le_iff₀ hz0] at b2
    rw [div_lt_iff₀ hρ, a2]
    nlinarith
  have e1 : neckFactor A U (θ t) ((c t).at' x) (expPolar p) = expPolar (Comp51.c51_nf d r (θ t, p)) := by
    rw [b3, neckFactor, a2]
  rw [e1] at c2 c3 c4
  refine ⟨c1, ?_, fun hy => ?_, c3, c4.symm⟩
  · rw [norm_expPolar', Real.exp_lt_one_iff] at c2
    nlinarith
  · have haw : a (θ t) ≠ 0 := hab.1 fun h => hy (by rw [a1.1, h, zero_mul])
    have hbw : b t ≠ 0 := fun h => hy (by rw [a3, h, gluingConst_zero])
    have e2 := congrArg norm a1.1
    rw [a3, a2, norm_mul, norm_gluingConst haw, norm_gluingConst hbw, Complex.norm_exp, ← Real.exp_add,
      Real.exp_eq_exp] at e2
    have e3 : Neck.glLength (a (θ t)) - Neck.glLength (b t) = (B (θ t)).re / (2 * Real.pi) := by
      rw [eq_div_iff (by positivity)]; linarith
    have e4 : (B (θ t)).re / (2 * Real.pi) ≤ M₀ := div_le_div_of_nonneg_right
      (((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (hsub a4 : ‖B (θ t)‖ < _).le) (by positivity)
    have e5 := hp2 (hab.2 haw)
    have e6 : (Comp51.c51_nf d r (θ t, p)).1 = p.1 + (d (θ t)).1 + (r (θ t, p)).1 := rfl
    have e7 : (d (θ t)).1 ≤ ‖d (θ t)‖ := (le_abs_self _).trans (norm_fst_le (d (θ t)))
    have e8 : (r (θ t, p)).1 ≤ 1 := ((le_abs_self _).trans (norm_fst_le (r (θ t, p)))).trans (hr1 p)
    rw [e6]; linarith

/-! ## 4. Families of isomorphisms -/

section Iso

variable {X Y : NodalSurface m} {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y}

/-- **A core-smooth family of isomorphisms** has this form at the nodal points `x`, `y` with
`c_x(w₀) = 0`, `g_{w₀}(x) = y`. -/
theorem IsoFamilyAt.neckFactorAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {c : P → PlumbingPar X} {c' : P → PlumbingPar Y} {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
    {f : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} {w₀ : P} (h : IsoFamilyAt 𝒟 𝒟' c c' g f w₀)
    (hs : ∀ᶠ w in 𝓝 w₀, CoreSmoothAt 𝒟 𝒟' id c c' g w ∧ SmoothPar id c' w) {x : nodalPts X} {y : nodalPts Y}
    (h0 : (c w₀).at' x = 0) (h0' : (c' w₀).at' y = 0)
    (hxy : g w₀ (𝒟.proj (c w₀) x.1) = 𝒟'.proj (c' w₀) y.1)
    (hxy' : g w₀ (𝒟.proj (c w₀) (partner x).1) = 𝒟'.proj (c' w₀) (partner y).1) :
    NeckFactorAt 𝒟 𝒟' id c c' g w₀ x y := by
  obtain ⟨A, B, U, ρ, hρ, hρ1, hA, hB, hU, hU0, hF⟩ := h.exists_neck_factor hs h0 h0' hxy hxy'
  refine ⟨A, B, U, ρ, hρ, hρ1, hA, hB, hU, hU0, h0, hF.mono fun w ⟨_, h2, h3⟩ => ⟨h2, fun z hz hz' => ?_⟩⟩
  obtain ⟨c1, c2, c3⟩ := h3 z hz hz'
  obtain ⟨q, q1, q2, q3⟩ := SmallDiskStructure.mem_annulusChart_iff.1 c2
  have c4 : 𝒟'.chart y q = neckFactor A U w ((c w).at' x) z := by
    rw [neckFactor, ← c3, neckRead, ← annulusChart_proj q1 q2]; exact congrArg _ q3
  have c5 : 𝒟'.pt y (neckFactor A U w ((c w).at' x) z) = q := by rw [← c4, pt_chart q2.1]
  refine ⟨c1, ?_, by rw [id, c5]; exact q1, by rw [id, c5]; exact q3.symm⟩
  rw [id, ← c4]; exact q2.2

/-- At every nodal point with parameter `0`, a core-smooth family of isomorphisms has this form at `x` and at its
partner. -/
theorem IsoFamilyAt.exists_neckFactorAt {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {c : P → PlumbingPar X} {c' : P → PlumbingPar Y} {g : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)}
    {f : ∀ t, 𝒟'.Glued (c' t) → 𝒟.Glued (c t)} {w₀ : P} (h : IsoFamilyAt 𝒟 𝒟' c c' g f w₀)
    (hs : ∀ᶠ w in 𝓝 w₀, CoreSmoothAt 𝒟 𝒟' id c c' g w ∧ SmoothPar id c' w) {x : nodalPts X}
    (h0 : (c w₀).at' x = 0) : ∃ y, NeckFactorAt 𝒟 𝒟' id c c' g w₀ x y ∧
      NeckFactorAt 𝒟 𝒟' id c c' g w₀ (partner x) (partner y) := by
  obtain ⟨y, h1, h2, h3⟩ := h.exists_node_image h0
  exact ⟨y, h.neckFactorAt hs h0 h1 h2 h3, h.neckFactorAt hs (by rwa [(c w₀).at_partner])
    (by rwa [(c' w₀).at_partner]) h3 (by rwa [partner_partner, partner_partner])⟩

end Iso

end GWMemoir.General
