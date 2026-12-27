import SFT.Building.NeckPairAt

/-!
# The trivializations at the ends of a neck on the tangent vectors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 to 11.3 and 18; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5.

The trivializations of the bundle `(a, u)^* T(ℝ × Q)` at the ends of a neck come from a chart `κ` of `Q`.  Here the existence theorems are given with the additional statement that for large `s` they are `(r, v) ↦ (r, dκ(u) v)`
on the tangent vectors, and with the values of the smooth element `h₀`.  This is needed for the comparison with the readings of the sections in the same chart.

* `CylEndAt.exists_endTriv_tan`, `exists_neckTriv_tan`: one end, and the two ends of a neck.
* **`exists_orbitGluing_tan`**, **`exists_nodeGluing_tan`**: the gluing parameters at an orbit and at a node.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm SFT.Filler
open SFT.Orbit (CRData)


/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

section End

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodedSurface} {W : EndSystem X}
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ}
  (𝒜 : Ambient J Φ) {ι : Type} [Fintype ι] {a : X.S → ℝ} {u : X.S → Q} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {A c : ℝ} {q : ℝ → Q}

/-- **The trivialization of the bundle of a map at an end**, as in `CylEndAt.exists_endTriv`, with its values on the tangent vectors: it is `1 ⊕ dκ`. -/
theorem CylEndAt.exists_endTriv_tan (h : W.IsSmoothCylMap J.Jtilde a u) (h1 : CylEndAt W J.Jtilde a u x φ A c q) (hx : W.IsDisk φ x) {κ : OpenPartialHomeomorph Q (ι → ℝ)}
    (hκ : IsDiffeoChart E κ) {J₀ : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} (hJ₀ : ContDiff ℝ ∞ J₀) (hq : ∀ t, q t ∈ κ.source) (hJ : ∀ t, ∀ᶠ q' in 𝓝 (q t), IsChartJ J κ J₀ q') :
    ∃ s₁ : ℝ, 0 ≤ s₁ ∧ (∀ p : ℝ × ℝ, s₁ < p.1 → u (X.polar φ p) ∈ κ.source) ∧ ∀ s₀, s₁ ≤ s₀ → ∀ V : ℝ × ℝ → Orbit.Tgt ι,
      (∀ p : ℝ × ℝ, s₀ < p.1 → V p = (a (X.polar φ p) - (A * p.1 + c), κ (u (X.polar φ p)))) → ∃ T : EndTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) x φ J₀ V, T.s₀ = s₀ ∧
        ∀ p : ℝ × ℝ, s₀ < p.1 → ∀ (b : ℝ) (v : E), T.L (X.polar φ p) (b, tanMap E Φ (u (X.polar φ p)) v) = (b, chartD (F := ι → ℝ) E κ (u (X.polar φ p)) v) := by
  obtain ⟨C⟩ := exists_chartFrame 𝒜 hκ (isCompact_loop h1) (range_subset_iff.2 hq) (by rintro _ ⟨t, rfl⟩; exact hJ t)
  have hu := (h.eventually x).2
  have ha := (h.eventually x).1
  have hU : ∀ t, q t ∈ C.U := fun t => C.subset (mem_range_self t)
  obtain ⟨s₁, hs₁⟩ := h1.eventually_mem 𝒜 hu C.isOpen C.subset
  refine ⟨max 0 s₁, le_max_left _ _, fun p hp => C.source (hs₁ p ((le_max_right _ _).trans hp.le)), fun s₀ hs₀ V hV => ?_⟩
  have h00 : 0 ≤ s₀ := (le_max_left _ _).trans hs₀
  have hUp : ∀ p : ℝ × ℝ, s₀ < p.1 → u (X.polar φ p) ∈ C.U := fun p hp => hs₁ p (((le_max_right _ _).trans hs₀).trans hp.le)
  have hpt : ∀ p : ℝ × ℝ, s₀ < p.1 → X.polar φ p ∉ W.pts := fun p hp => hx.polar_notMem (h00.trans hp.le)
  -- the map in the chart
  let V' : ℝ × ℝ → Orbit.Tgt ι := fun p => (a (X.polar φ p) - (A * p.1 + c), C.G (Φ (u (X.polar φ p))))
  have hVV : ∀ p : ℝ × ℝ, s₀ < p.1 → V =ᶠ[𝓝 p] V' := fun p hp => by
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with p' hp'
    rw [hV p' hp']; exact Prod.ext rfl (C.G_eq _ (hUp p' hp')).symm
  have hV2 : ∀ p : ℝ × ℝ, s₀ < p.1 → (V p).2 = C.G (Φ (u (X.polar φ p))) := fun p hp => congrArg Prod.snd (hVV p hp).eq_of_nhds
  have hG := h1.smooth_loop 𝒜
  have hGl : ContDiff ℝ ∞ fun t => C.G (Φ (q t)) := C.smooth_G.comp hG
  have hΛl : ContDiff ℝ ∞ fun t => C.Λ' (Φ (q t)) := C.smooth_Λ'.comp hG
  have pl := h1.per_loop (Φ := Φ)
  have sV' : ∀ p : ℝ × ℝ, s₀ < p.1 → ContDiffAt ℝ ∞ V' p := fun p hp =>
    ((hx.smooth_polar_of (fun y hy => (h.smooth y hy).1) (h00.trans_lt hp)).sub ((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffAt).prodMk
      (C.smooth_G.contDiffAt.comp p (hx.smooth_polar_of (fun y hy => smooth_emb 𝒜 (h.smooth y hy).2) (h00.trans_lt hp)))
  -- the asymptotics
  have a0 := h1.asy_emb 𝒜 hu
  have aL := a0.comp_loop (w := fun t => Φ (q t)) hG pl C.smooth_Λ'
  have aG := a0.comp_loop (w := fun t => Φ (q t)) hG pl C.smooth_G
  have aA : Asy (fun m => W.w m x) (fun p => a (X.polar φ p) - (A * p.1 + c)) fun _ => (0 : ℝ) :=
    Asy.of_loop (w := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl) (s₁ := s₀ + 1)
      (fun p hp => (hx.smooth_polar_of (fun y hy => (h.smooth y hy).1) (by linarith)).sub ((contDiff_const.mul contDiff_fst).add contDiff_const).contDiffAt)
      (fun s t _ => by rw [NodedSurface.polar_add_one]) fun k m => by simpa only [sub_zero] using h1.a_cls k m
  have aV := aA.prodMk aG
  have aT := h1.lim_term 𝒜 ha hu
  have hd : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G}, ContDiff ℝ ∞ f → ∀ p : ℝ × ℝ,
      fderiv ℝ (fun p : ℝ × ℝ => f p.2) p (1, 0) = 0 ∧ fderiv ℝ (fun p : ℝ × ℝ => f p.2) p (0, 1) = deriv f p.2 := fun {G} _ _ {f} hf p => by
    have g1 : HasFDerivAt (fun p : ℝ × ℝ => f p.2) _ p :=
      ((hf.differentiable (by simp) p.2).hasDerivAt.hasFDerivAt).comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    rw [g1.fderiv]; simp
  have hdp : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G}, (∀ t, f (t + 1) = f t) → ∀ t, deriv f (t + 1) = deriv f t := fun {G} _ _ {f} hf t => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hf)
  have a1 := (aL.fderiv.1).congr (s := 0) (fun _ _ => rfl) fun p _ => (hd hΛl p).1
  have a2 := (aL.fderiv.2).congr (s := 0) (fun _ _ => rfl) fun p _ => (hd hΛl p).2
  have hvl : ContDiff ℝ ∞ fun t => ((0 : ℝ), C.G (Φ (q t))) := contDiff_const.prodMk hGl
  have hvd : ∀ t, deriv (fun t => ((0 : ℝ), C.G (Φ (q t)))) t = (0, deriv (fun t => C.G (Φ (q t))) t) := fun t =>
    ((hasDerivAt_const t (0 : ℝ)).prodMk (hGl.differentiable (by simp) t).hasDerivAt).deriv
  have a3 := (aV.fderiv.2).congr (s := 0) (fun _ _ => rfl) fun p _ => (hd hvl p).2.trans (hvd p.2)
  have hdG : ContDiff ℝ ∞ (deriv fun t => Φ (q t)) := (contDiff_infty_iff_deriv.1 hG).2
  have hzB : ContDiff ℝ ∞ fun t => 𝒜.zB (Φ (q t)) ((A, 0), (0, deriv (fun t => Φ (q t)) t)) :=
    𝒜.contDiff_zB.comp (f := fun t => (Φ (q t), (((A, 0) : ℝ × (I → ℝ)), ((0 : ℝ), deriv (fun t => Φ (q t)) t)))) (hG.prodMk (contDiff_const.prodMk (contDiff_const.prodMk hdG)))
  have key := (a0.prodMk (a1.prodMk (a2.prodMk (aT.prodMk a3)))).comp_loop
    (w := fun t => (Φ (q t), (0 : Orbit.Tgt ι →L[ℝ] ℝ × (I → ℝ)), deriv (fun t => C.Λ' (Φ (q t))) t, 𝒜.zB (Φ (q t)) ((A, 0), (0, deriv (fun t => Φ (q t)) t)),
      ((0 : ℝ), deriv (fun t => C.G (Φ (q t))) t)))
    (hG.prodMk (contDiff_const.prodMk ((contDiff_infty_iff_deriv.1 hΛl).2.prodMk (hzB.prodMk (contDiff_const.prodMk (contDiff_infty_iff_deriv.1 hGl).2)))))
    (fun t => by
      have e1 := pl t
      have e2 := hdp (f := fun t => Φ (q t)) pl t
      have e3 := hdp (f := fun t => C.Λ' (Φ (q t))) (fun t => by rw [pl]) t
      have e4 := hdp (f := fun t => C.G (Φ (q t))) (fun t => by rw [pl]) t
      rw [e1, e2, e3, e4]) (C.smooth_restFn 𝒜 hJ₀)
  refine ⟨{
    L := fun y => C.Λ 𝒜 (Φ (u y))
    L' := fun y => C.Λ' (Φ (u y))
    s₀ := s₀
    s₀_nonneg := h00
    coeff_L := h.coeff 𝒜 (C.smooth_Λ 𝒜)
    coeff_L' := h.coeff 𝒜 C.smooth_Λ'
    smooth_J := hJ₀
    smooth_V := fun p hp => (sV' p hp).congr_of_eventuallyEq (hVV p hp)
    per_V := fun s t hs => by rw [hV _ hs, hV _ hs, NodedSurface.polar_add_one]
    smooth_A := fun p hp => smooth_termAt 𝒜 h hx (h00.trans_lt hp)
    L_L' := fun p hp v => C.Λ_Λ' 𝒜 (hUp p hp) v
    L'_L := fun p hp v => C.Λ'_Λ 𝒜 (hUp p hp) v
    L_K := fun p hp v => by rw [hV p hp]; exact C.Λ_aK 𝒜 (hUp p hp) v
    decay := fun k m => ?_ }, rfl, fun p hp b v => ?_⟩
  swap
  · change C.Λ 𝒜 (Φ (u (X.polar φ p))) _ = _
    rw [ChartFrame.Λ, ContinuousLinearMap.comp_apply, show 𝒜.aP (Φ (u (X.polar φ p))) (b, tanMap E Φ (u (X.polar φ p)) v) = (b, tanMap E Φ (u (X.polar φ p)) v) from 𝒜.aP_tv b v, idProd_apply, C.link _ (hUp p hp)]
  refine (key.cls k m).congr (s₁ := s₀ + 1) fun p hp => ?_
  have hp' : s₀ < p.1 := by linarith
  beta_reduce
  rw [C.restFn_limit 𝒜 hJ₀ h1 hU, sub_zero, C.restTerm_eq 𝒜 h (hV2 p hp') (hVV p hp').fderiv_eq]

end End

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {X : NodedSurface} {W : EndSystem X}
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] [DecidableEq I] {Φ : Q → I → ℝ}
  (𝒜 : Ambient J Φ) {ι : Type} [Fintype ι] {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u)

section Triv

variable {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Dx Dy : CRData P ι} {A c : Bool → ℝ} {q : Bool → ℝ → Q}

/-- **The two ends of a neck**, as in `exists_neckTriv`, with the trivializations on the tangent vectors. -/
theorem exists_neckTriv_tan {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (h0 : 0 < δ 0) (hmono : StrictMono δ) (h1 : ∀ b, CylEndAt W J.Jtilde a u (𝓔.x b) (𝓔.φ b) (A b) (c b) (q b))
    {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) (hq : ∀ b t, q b t ∈ κ.source)
    (hx : ∀ t, ∀ᶠ q' in 𝓝 (q true t), IsChartJ J κ (fun z => Dx.J (0, z)) q') (hy : ∀ t, ∀ᶠ q' in 𝓝 (q false t), IsChartJ J κ (fun z => Dy.J (0, z)) q')
    (lx : ∀ t, κ (q true t) = Dx.q (0, t)) (ly : ∀ t, κ (q false t) = Dy.q (0, -t)) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (f₀ : Bool → ℝ × ℝ → Orbit.Tgt ι),
      𝒯.J₀ true = (fun z => Dx.J (0, z)) ∧ 𝒯.J₀ false = (fun z => Dy.J (0, z)) ∧ (∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) ∧
        IsRep (show 2 ≤ ℓ + 1 + 0 by omega) h₀ f₀ ∧ (∀ b y, 𝒯.V b y = neckEndVal Dx Dy f₀ b y) ∧
          ∀ b (y : ℝ × ℝ), 𝒯.s₀ < y.1 → 𝒯.V b y = (a (X.polar (𝓔.φ b) y) - (A b * y.1 + c b), κ (u (X.polar (𝓔.φ b) y))) ∧
            ∀ (r : ℝ) (v : E), (𝒯.T b).L (X.polar (𝓔.φ b) y) (r, tanMap E Φ (u (X.polar (𝓔.φ b) y)) v) = (r, chartD (F := ι → ℝ) E κ (u (X.polar (𝓔.φ b) y)) v) := by
  obtain ⟨𝒯, h₀, f₀, a1, a2, a3, a4, a5, a6⟩ := exists_neckTriv 𝒜 h 𝓔 hℓ h0 hmono h1 hκ hq hx hy lx ly
  have hJ : ∀ b t, ∀ᶠ q' in 𝓝 (q b t), IsChartJ J κ (𝒯.J₀ b) q' := fun b t => by
    cases b
    · rw [a2]; exact hy t
    · rw [a1]; exact hx t
  choose s₁ hs₁ hU T using fun b => (h1 b).exists_endTriv_tan 𝒜 h (𝓔.disk b) hκ (𝒯.T b).smooth_J (hq b) (hJ b)
  -- the same `J₀` and `V`, and a larger `s₀`
  set s : ℝ := max 𝒯.s₀ (max (s₁ true) (s₁ false)) with hs
  have hsb : ∀ b, s₁ b ≤ s := fun b => by cases b; exacts [(le_max_right _ _).trans (le_max_right _ _), (le_max_left _ _).trans (le_max_right _ _)]
  choose T' h2 h3 using fun b => T b s (hsb b) (𝒯.V b) fun p hp => (a6 b p ((le_max_left _ _).trans_lt hp)).2
  let 𝒯' : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι := ⟨𝒯.J₀, 𝒯.V, T'⟩
  have h4 : 𝒯'.s₀ = s := by
    change max 1 (max (T' true).s₀ (T' false).s₀) = s
    rw [h2, h2, max_self, max_eq_right (𝒯.one_le.trans (le_max_left _ _))]
  refine ⟨𝒯', h₀, f₀, a1, a2, a3, a4, a5, fun b y hy => ?_⟩
  rw [h4] at hy
  exact ⟨(a6 b y ((le_max_left _ _).trans_lt hy)).2, h3 b y hy⟩

end Triv

section Orbit

variable [T2Space Q] [DecidableEq ι] {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {P : PeriodicOrbit E Q} {γ γ₁ γ₂ : EmbeddedLoop E Q}

include 𝒜 in
/-- **The gluing parameters at an orbit**, as in `exists_orbitGluing`, for a chart `e` with domain in the one of `c₀`, with the trivializations on the tangent vectors and the values of `h₀`. -/
theorem exists_orbitGluing_tan (hι : Fintype.card ι = finrank ℝ E) {cx cy : ℝ} (h1 : OrbitEndAt W J a u (𝓔.x true) (𝓔.φ true) 1 cx P γ₁) (h2 : OrbitEndAt W J a u (𝓔.x false) (𝓔.φ false) (-1) cy P γ₂)
    (hγ : γ ∈ P.reps) (c₀ : OrbitChart E (γ.1 : S¹ → Q) ι) {e : OpenPartialHomeomorph Q (ι → ℝ)} (e1 : e.source ⊆ c₀.U) (e1' : ∀ t, γ.1 t ∈ e.source) (e2 : ⇑e = c₀.Φ) (e3 : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target)
    {𝒥 : (ι → ℝ) → Orbit.Tgt ι →L[ℝ] Orbit.Tgt ι} (hA : ContDiff ℝ ∞ 𝒥) (hE : c₀.Extends J 𝒥) (p₀ : Par4)
    (l1 : ∀ t : ℝ, γ₁.1 ((1 * P.k * t : ℝ) : S¹) = γ.1 ((P.k * t + phX p₀ 0 : ℝ) : S¹)) (l2 : ∀ t : ℝ, γ₂.1 ((-1 * P.k * t : ℝ) : S¹) = γ.1 ((P.k * (-t) + phY P.k p₀ 0 : ℝ) : S¹))
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)),
      (GluingFamily 𝒯 {b : ℝ × ℝ × ℝ | 0 ≤ b.1}
        fun b => linGlued (c₀.neck γ.2 hA (k_ne_zero P) P.T p₀) (c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) hℓ δ h0 hmono hβ hh (orbGl b)) ∧
        ∃ f₀ : Bool → ℝ × ℝ → Orbit.Tgt ι, IsRep (show 2 ≤ ℓ + 1 + 0 by omega) h₀ f₀ ∧ ∀ b (y : ℝ × ℝ), 𝒯.s₀ < y.1 →
          neckEndVal (c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀)) f₀ b y = (a (X.polar (𝓔.φ b) y) - ((if b then 1 * P.T else -1 * P.T) * y.1 + if b then cx else cy), e (u (X.polar (𝓔.φ b) y))) ∧
            ∀ (r : ℝ) (v : E), (𝒯.T b).L (X.polar (𝓔.φ b) y) (r, tanMap E Φ (u (X.polar (𝓔.φ b) y)) v) = (r, chartD (F := ι → ℝ) E e (u (X.polar (𝓔.φ b) y)) v) := by
  have hκ : IsDiffeoChart E e := ⟨by rw [e2]; exact c₀.smooth.mono e1, e3⟩
  have hc : ∀ q ∈ c₀.U, IsChartJ J e 𝒥 q := fun q hq a' ξ => by
    have := hE q hq a' ξ
    rw [← e2] at this
    exact this
  let q : Bool → ℝ → Q := fun b t => if b then γ₁.1 ((1 * P.k * t : ℝ) : S¹) else γ₂.1 ((-1 * P.k * t : ℝ) : S¹)
  have hqU : ∀ b t, q b t ∈ c₀.U := fun b t => by
    cases b
    · change γ₂.1 _ ∈ _; rw [l2]; exact c₀.mem _
    · change γ₁.1 _ ∈ _; rw [l1]; exact c₀.mem _
  have hqe : ∀ b t, q b t ∈ e.source := fun b t => by
    cases b
    · change γ₂.1 _ ∈ _; rw [l2]; exact e1' _
    · change γ₁.1 _ ∈ _; rw [l1]; exact e1' _
  have hJ : ∀ b t, ∀ᶠ q' in 𝓝 (q b t), IsChartJ J e 𝒥 q' := fun b t => eventually_of_mem (c₀.isOpen.mem_nhds (hqU b t)) hc
  have hw : ∀ m, IsAdmissibleWeight J P (δ m) ∧ δ m < 2 * Real.pi := fun m => ⟨by rw [← 𝓔.wt true m]; exact h1.adm m, hδ m⟩
  obtain ⟨𝒯, h₀, f₀, a1, a2, hh, a3, a4, a5⟩ := exists_neckTriv_tan 𝒜 h 𝓔 (Dx := c₀.dataAt γ.2 hA P.k (contDiff_phX p₀)) (Dy := c₀.dataAt γ.2 hA P.k (contDiff_phY P.k p₀))
    (A := fun b => if b then 1 * P.T else -1 * P.T) (c := fun b => if b then cx else cy) (q := q) hℓ h0 hmono
    (fun b => by cases b; exacts [h2.end_, h1.end_]) hκ hqe (hJ true) (hJ false)
    (fun t => by rw [e2]; exact congrArg c₀.Φ (l1 t)) (fun t => by rw [e2]; exact congrArg c₀.Φ (l2 t))
  refine ⟨𝒯, h₀, hh, ?_, f₀, a3, fun b y hy => ⟨by rw [← a4]; exact (a5 b y hy).1, (a5 b y hy).2⟩⟩
  obtain ⟨ρ, b1, b2, b3, b4⟩ := exists_sup_weight h0 hmono fun m => (hw m).2
  obtain ⟨Ψ, g1, g2⟩ := exists_neckFrame_rep (J := J) c₀ hι hA h1.reeb γ.2 hγ hE p₀ (closedBall 0 1) b1 (fun μ hμ => b4 _ fun m => le_abs_of_admissible (hw m).1 hμ) b2
  have hC := isCRNeck_orbit h1.reeb hγ c₀ hA hE p₀
  have hz := zero_mem_neck c₀ γ.2 hA (k_ne_zero P) P.T_pos p₀
  exact gluingFamily_linGlued 𝒯 hC hℓ h0 hmono hβ hh hz (coreGl_zero P.T (p₀ + 0)) (isLocal_linPairAt 𝒯 hℓ h0 hmono hh a3 a1 a2 fun b y _ => a4 b y) orbGl
    (fun b => linPairAt_congr hℓ δ h0 hmono hh (fun _ => rfl) (fun _ => rfl) (fun t => congrArg (fun x => c₀.hat (P.k * t + x)) (phX_orbGl p₀ b)) fun t => congrArg (fun x => c₀.hat (P.k * t + x)) (phY_orbGl P.k p₀ b))
    isPartialQuadrant_nonneg (exists_localPar_linGlued_at g2 hC (isCompact_closedBall _ _) (closedBall_mem_nhds _ one_pos) hz (coreGl_zero P.T (p₀ + 0)) hℓ δ h0 hmono (fun m => by rw [g1]; exact b3 m) hβ hh)

end Orbit

section Node

variable [DecidableEq ι] {δ : ℕ → ℝ} (𝓔 : PairEnds W δ) {𝒥 : ℂ × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ 𝒥)

include 𝒜 in
/-- **The gluing parameter at a node**, as in `exists_nodeGluing`, with the trivializations on the tangent vectors and the values of `h₀`. -/
theorem exists_nodeGluing_tan {cx cy : ℝ} {q₀ : Q} (h1 : CylEndAt W J.Jtilde a u (𝓔.x true) (𝓔.φ true) 0 cx fun _ => q₀) (h2 : CylEndAt W J.Jtilde a u (𝓔.x false) (𝓔.φ false) 0 cy fun _ => q₀)
    {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) (hq : q₀ ∈ κ.source) (hc : ∀ᶠ q in 𝓝 q₀, IsChartJ J κ (fun z => 𝒥 (0, z)) q)
    (hJ2 : ∀ᶠ x in 𝓝 ((0 : ℂ), κ q₀), ∀ v, 𝒥 x (𝒥 x v) = -v) (hJc : ∀ a z, 𝒥 (a, z) = 𝒥 (0, z)) (hg4 : ∀ p ∈ ball (0 : ℂ) (1 / 4), ‖p‖ < 1 / 4)
    (h0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (𝒯 : NeckTriv (mapBundle 𝒜 h) (mapTerm 𝒜 a u) 𝓔 ι) (h₀ : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0) (hh : ∀ m, h₀ ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)),
      (GluingFamily 𝒯 (univ : Set ℂ) fun a => linGlued (Node.neck hJ (contDiff_const (c := κ q₀)) isOpen_ball contDiffOn_id hg4) (Node.crData hJ (contDiff_const (c := κ q₀)))
        (Node.crData hJ (contDiff_const (c := κ q₀))) hℓ δ h0 hmono hβ hh a) ∧
        ∃ f₀ : Bool → ℝ × ℝ → Orbit.Tgt ι, IsRep (show 2 ≤ ℓ + 1 + 0 by omega) h₀ f₀ ∧ ∀ b (y : ℝ × ℝ), 𝒯.s₀ < y.1 →
          neckEndVal (Node.crData hJ (contDiff_const (c := κ q₀))) (Node.crData hJ (contDiff_const (c := κ q₀))) f₀ b y = (a (X.polar (𝓔.φ b) y) - ((if b then 0 else 0) * y.1 + if b then cx else cy), κ (u (X.polar (𝓔.φ b) y))) ∧
            ∀ (r : ℝ) (v : E), (𝒯.T b).L (X.polar (𝓔.φ b) y) (r, tanMap E Φ (u (X.polar (𝓔.φ b) y)) v) = (r, chartD (F := ι → ℝ) E κ (u (X.polar (𝓔.φ b) y)) v) := by
  have hb : ContDiff ℝ ∞ fun _ : ℂ => κ q₀ := contDiff_const
  obtain ⟨𝒯, h₀, f₀, a1, a2, hh, a3, a4, a5⟩ := exists_neckTriv_tan 𝒜 h 𝓔 (Dx := Node.crData hJ hb) (Dy := Node.crData hJ hb) (A := fun _ => 0) (c := fun b => if b then cx else cy)
    (q := fun _ _ => q₀) hℓ h0 hmono (fun b => by cases b; exacts [h2, h1]) hκ (fun _ _ => hq) (fun _ => hc) (fun _ => hc) (fun _ => rfl) fun _ => rfl
  refine ⟨𝒯, h₀, hh, ?_, f₀, a3, fun b y hy => ⟨by rw [← a4]; simpa using (a5 b y hy).1, (a5 b y hy).2⟩⟩
  obtain ⟨K, hK0, hK, Ψ, g1, g2⟩ := SFT.Filler.exists_neckFrame_node hJ hb isOpen_ball contDiffOn_id hg4 hJ2
  have hC := isCRNeck_node hJ hb isOpen_ball contDiffOn_id hg4
  have hz : (0 : ℂ) ∈ (Node.neck hJ hb isOpen_ball contDiffOn_id hg4).D ∩ (Node.neck hJ hb isOpen_ball contDiffOn_id hg4).C := ⟨mem_ball_self (by norm_num), mem_univ _⟩
  exact gluingFamily_linGlued 𝒯 hC hℓ h0 hmono hβ hh hz rfl (isLocal_linPairAt 𝒯 hℓ h0 hmono hh a3 a1 a2 fun b y _ => a4 b y) (ContinuousLinearMap.id ℝ ℂ)
    (fun b => linPairAt_congr hℓ δ h0 hmono hh (fun z => hJc _ z) (fun z => hJc _ z) (fun _ => rfl) fun _ => rfl) (isPartialQuadrant_univ _)
    (exists_localPar_linGlued_at g2 hC hK hK0 hz rfl hℓ δ h0 hmono (fun m => by rw [g1]; exact hδ m) hβ hh)

end Node

end SFT
